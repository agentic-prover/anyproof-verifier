"""One module per existing tool that AnyProof can call. Each module defines BACKEND, an instance of a
subclass of ap.engine.backends.Backend with `adapter = True`. It replaces the registry's placeholder
row of the same name. A module that fails to import is left out.

The contract of an adapter (see backends.Backend and the Esbmc class for a complete example):

    name, langs, method     method is backends.DEDUCTIVE (a proof), BOUNDED, TESTING, or FINDER: a tool that
                            is known to miss failures. A finder answers only potential_counterexample or
                            inconclusive (backends.nothing_found); backends.assist enforces it
    trust                   what a positive result rests on, in one sentence
    install                 how the tool is installed
    executes_code           True if the tool runs the project's code (then it is used only when chosen)
    detect()                the tool's version string, or None when it is not installed
    check(text, lang, func, spec, options) -> None, or a dict with "status":
        None                     the tool does not apply, or the written contract cannot be stated for it
                                 exactly: never check a different claim from the one written
        "tool_proved"            only from a DEDUCTIVE tool: it proved the contract as translated
        "bounded_no_violation"   no violation within a stated bound ("bound", "reason"). Add "within", the limits in
                                 words, only when the tool itself showed that it covered every input and path
                                 inside them: the result is then called a bounded proof
        "tested_no_violation"    only from a TESTING tool: N generated inputs passed ("reason" says N)
        "potential_counterexample"  "failures": [{"what", "inputs": {param: value}, "line", "reason"}];
                                 AnyProof runs the real function on the inputs; only a failing real run
                                 is reported as a failure
        "inconclusive"           with "reason" (timeout, tool error, unsupported construct)

A positive result must never be stronger than the tool's method. A tool error is "inconclusive".
"""
