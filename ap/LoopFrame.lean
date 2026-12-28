/- Only the closed counted-loop grammar can enter this model. Local integer
   stores and the fixed built-in range iterator do not affect external state.
   Failed arithmetic can fault with arbitrary external observations. -/
namespace AffineVC

inductive ObservedLoop (fixed : Bool) (limit step : Int) {Heap Event : Type} :
    Int → Int → Heap → List Event → Option Int → Heap → List Event → Prop where
  | done {i a h es} (exit : ¬ i < limit) :
      ObservedLoop fixed limit step i a h es (some a) h es
  | fault {i a h es other trace} (enter : i < limit)
      (bad : ¬ (branchSafe fixed a step 0 plusStep ∧ branchSafe fixed i 1 0 plusStep)) :
      ObservedLoop fixed limit step i a h es none other trace
  | more {i a h es r other trace} (enter : i < limit)
      (safeAdd : branchSafe fixed a step 0 plusStep)
      (safeInc : branchSafe fixed i 1 0 plusStep)
      (rest : ObservedLoop fixed limit step (branchValue fixed i 1 0 plusStep)
        (branchValue fixed a step 0 plusStep) h es r other trace) :
      ObservedLoop fixed limit step i a h es r other trace

theorem loopObservation {fixed : Bool} {limit step i a r : Int}
    (run : GuardRun fixed limit step i a r) {Heap Event : Type} (h : Heap) (es : List Event) :
    ObservedLoop fixed limit step i a h es (some r) h es ∧
    ∀ out h' es', ObservedLoop fixed limit step i a h es out h' es' →
      out = some r ∧ h' = h ∧ es' = es := by
  induction run with
  | done exit =>
    refine ⟨.done exit, ?_⟩
    intro out h' es' other
    cases other with
    | done => exact ⟨rfl,rfl,rfl⟩
    | more enter => exact False.elim (exit enter)
    | fault enter => exact False.elim (exit enter)
  | more enter update advance _ ih =>
    refine ⟨.more enter update advance ih.1, ?_⟩
    intro out h' es' other
    cases other with
    | done exit => exact False.elim (exit enter)
    | fault _ bad => exact False.elim (bad ⟨update,advance⟩)
    | more _ _ _ rest => exact ih.2 _ _ _ rest

def loopFrame (fixed : Bool) (x y z : Int) (p : CountedLoop) : Prop :=
  let limit := branchValue fixed x y z p.limit
  let a := branchValue fixed x y z p.init
  branchSafe fixed x y z p.init ∧ branchSafe fixed x y z p.limit ∧
  ∀ (Heap Event : Type) (h : Heap) (es : List Event), ∃ r,
    ObservedLoop fixed limit p.step 0 a h es (some r) h es ∧
    ∀ out h' es', ObservedLoop fixed limit p.step 0 a h es out h' es' →
      out = some r ∧ h' = h ∧ es' = es

theorem loopFrameSound {fixed : Bool} {x y z : Int} {p : CountedLoop} {post : Int → Prop}
    (ok : guardedExecution fixed x y z p post) : loopFrame fixed x y z p := by
  obtain ⟨start,limit,⟨r,run⟩,_⟩ := ok
  exact ⟨start,limit,fun _ _ h es => ⟨r,loopObservation run h es⟩⟩

def paramFrame (fixed : Bool) (x y z : Int) (p : ParamLoop) : Prop :=
  branchSafe fixed x y z p.amount ∧
    loopFrame fixed x y z ⟨p.init,p.limit,branchValue fixed x y z p.amount⟩

theorem paramFrameSound {fixed : Bool} {x y z : Int} {p : ParamLoop}
    (ok : paramExec fixed true x y z p) : paramFrame fixed x y z p :=
  ⟨ok.1,loopFrameSound ok.2⟩

def loopFrameText (kind claim : WordBytes) : Bool :=
  (kind == asciiWord "effects" &&
    [asciiWord "No side effects",asciiWord "none",asciiWord "no mutation, state write or I/O"].contains claim) ||
  (kind == asciiWord "raises" &&
    [asciiWord "No exceptions for valid inputs",asciiWord "None for valid inputs"].contains claim)

end AffineVC
