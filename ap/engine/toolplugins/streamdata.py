"""StreamData: property-based testing with shrinking, for Elixir. A test, never a proof.

Everything but the generators is in proper.py (`Beam`): the runner of the Elixir language plug-in compiles the user's
file, refuses one that reaches outside, and calls the real function; the plug-in's evaluator decides. Here
`StreamData.check_all` makes the arguments from the types of the `@spec` and shrinks a failing input. The seed is fixed.
"""
from ..langplugins import elixir
from .proper import CASES, Beam

STREAMDATA = r"""
-module(ap_tool).
-export([run/2]).
-define(SD, 'Elixir.StreamData').

run(#{types := Ts, pool := Pool, tries := N, seed := Seed}, One) ->
    ?SD:check_all(?SD:fixed_list([gen(T, Pool) || T <- Ts]), [{initial_seed, {0, 0, Seed}}, {max_runs, N}, {max_shrinking_steps, 400}],
        fun(Xs) ->
            case One([to(T, X) || {T, X} <- lists:zip(Ts, Xs)]) of
                fail -> {error, Xs};
                _ -> {ok, nil}              % an input that is not counted does not stop the search
            end
        end).

gen({int, Lo, Hi}, Pool) ->
    Own = case {Lo, Hi} of
        {none, none} -> ?SD:integer();
        {none, _} -> ?SD:map(?SD:non_negative_integer(), fun(X) -> Hi - X end);
        {_, none} -> ?SD:map(?SD:non_negative_integer(), fun(X) -> Lo + X end);
        _ -> ?SD:integer('Elixir.Range':new(Lo, Hi))
    end,
    case [V || V <- Pool, inside(V, Lo, Hi)] ++ [V || V <- [Lo, Hi], V =/= none] of
        [] -> Own;
        Vs -> ?SD:frequency([{3, Own}, {1, ?SD:member_of(Vs)}])
    end;
gen(bool, _) -> ?SD:boolean();
gen(float, _) -> ?SD:float();
gen(number, _) -> ?SD:one_of([?SD:float(), ?SD:integer()]);
gen({text, _, Some}, _) -> many(Some, ?SD:frequency([
    {6, ?SD:integer('Elixir.Range':new(32, 126))}, {1, ?SD:member_of([9, 10, 233, 955, 8364, 128512])}]));
gen({list, T, Some}, Pool) -> many(Some, gen(T, Pool)).

many(true, G) -> ?SD:list_of(G, [{min_length, 1}, {max_length, 25}]);
many(false, G) -> ?SD:list_of(G, [{max_length, 25}]).
""" + CASES


class StreamData(Beam):
    name, langs = "streamdata", ("elixir",)
    title, folder, probe, driver, plug, TRIES = ("StreamData", "streamdata", "Elixir.StreamData.beam", STREAMDATA,
                                                 elixir.LANGUAGE, 6)
    trust = ("generated inputs only: StreamData's generators for the types of the @spec, the requires clauses used as a filter, "
             "and the clauses evaluated by AnyProof on what the real function returned; a passing run says nothing about other inputs")
    install = ("StreamData from hex.pm (package stream_data), its lib/stream_data.ex and lib/stream_data/lazy_tree.ex compiled "
               "with elixirc into ~/.anyproof/tools/streamdata/ebin")


BACKEND = StreamData()
