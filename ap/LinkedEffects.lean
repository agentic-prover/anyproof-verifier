/- A caller may perform local integer steps and invoke only the statically
   bound helper. Unknown operations can emit arbitrary events or change state.
   The helper's external behavior is checked independently on its own words. -/
namespace AffineVC

def callerLocal (minor arity : Nat) (word : CodeUnit) : Bool :=
  localIntegerWord minor word || word == (116,1) ||
    (minor == 11 && word == (166,arity))

inductive NamedTrace (minor arity : Nat) (caller callee : List CodeUnit) {Heap Event : Type} :
    Heap → Heap → List Event → Prop where
  | done (h) : NamedTrace minor arity caller callee h h []
  | localStep {h last events w} (fetch : w ∈ caller) (ok : callerLocal minor arity w = true)
      (rest : NamedTrace minor arity caller callee h last events) :
      NamedTrace minor arity caller callee h last events
  | invoke {h next last emitted events} (fetch : (171,arity) ∈ caller)
      (body : ExternalTrace minor callee h next emitted)
      (rest : NamedTrace minor arity caller callee next last events) :
      NamedTrace minor arity caller callee h last (emitted ++ events)
  | unknown {h next last events w} (fetch : w ∈ caller)
      (other : (callerLocal minor arity w || w == (171,arity)) = false)
      (emitted : List Event) (rest : NamedTrace minor arity caller callee next last events) :
      NamedTrace minor arity caller callee h last (emitted ++ events)

def namedPreserved (minor arity : Nat) (caller callee : List CodeUnit) : Prop :=
  ∀ (Heap Event : Type) (h last : Heap) (events : List Event),
    NamedTrace minor arity caller callee h last events → last = h ∧ events = []

theorem namedSound {minor arity : Nat} {caller callee : List CodeUnit}
    (closed : caller.all (fun w => callerLocal minor arity w || w == (171,arity)) = true)
    (bodyClosed : callee.all (localIntegerWord minor) = true) :
    namedPreserved minor arity caller callee := by
  intro Heap Event h last events run
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | localStep _ _ _ ih => exact ih
  | invoke _ body _ ih =>
    obtain ⟨rfl,rfl⟩ := frameSound bodyClosed Heap Event _ _ _ body
    exact ih
  | unknown fetch other _ _ _ =>
    have ok := List.all_eq_true.mp closed _ fetch
    simp only [other] at ok
    contradiction

end AffineVC
