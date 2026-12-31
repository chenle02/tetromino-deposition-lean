/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.GapEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W A D Y : List (Label L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}

variable {F : Ω → List (Label L)}

omit [NeZero L] in
lemma inner_law (α : unitInterval) (h : Time) (c : ℝ) (p : ZMod L → Bool)
    (hc : MeasurableSet C)
    (hm : ∀ w, MeasurableSet {ω | F ω = w}) (hv : ∀ z ∈ V, p z.1 = false)
    (hF : ∀ Z, P.real {ω | ω ∈ C ∧ F ω = Z} = c * wordMass α h Z) :
    ∀ Y, (∀ z ∈ Y, p z.1 = true) →
      P.real {ω | (ω ∈ C ∧ outsidePart p (F ω) = V) ∧ withinPart p (F ω) = Y} =
        c * Real.exp (-((L:ℝ)*h)) * listFactor α h V * listFactor α h Y := by
  intro Y hy
  have he := filtered_lists (P:=P) (A:=Y) (D:=V) (α:=α) (h:=h)
    (c:=c * Real.exp (-((L:ℝ)*h))) (f:=fun z => p z.1) hc hm hy hv
    (fun Z _ _ => by rw [hF,word_factor,mul_assoc])
  rw [mul_right_comm _ (listFactor α h V),← he]
  congr 1
  ext ω
  exact and_assoc.trans (and_congr Iff.rfl and_comm)

end Competition

open Competition

universe v

theorem spacingMass : SpacingMass.{v} := by
  intro d L _ s t T hst htT α Ω _ P _ N B g p i hp U W A D V ha hv R keep X
  let : MeasurableSpace (List (Label L)) := ⊤
  let : MeasurableSingletonClass (List (Label L)) := ⟨fun _ => trivial⟩
  obtain ⟨mu,mv,mw,hl⟩ := (windowWords d L s t T hst htT).2 α Ω P N B g
  let C := {ω | R t T ω = U ∧ R 0 s ω = W}
  have hc : MeasurableSet C := (mu (measurableSet_singleton U)).inter
    (mw (measurableSet_singleton W))
  have hx : Measurable X := (measurable_of_countable (withinPart p)).comp mv
  have hk : MeasurableSet {ω | ω ∈ C ∧ outsidePart p (R s t ω) = V} :=
    hc.inter (mv (Set.to_countable {Z | outsidePart p Z = V}).measurableSet)
  let c := wordMass α (T-t) U * wordMass α s W
  have hf : ∀ Z, P.real {ω | ω ∈ C ∧ R s t ω = Z} = c * wordMass α (t-s) Z := by
    intro Z
    have he : {ω | ω ∈ C ∧ R s t ω = Z} =
        {ω | R t T ω = U ∧ R s t ω = Z ∧ R 0 s ω = W} := by
      ext ω
      exact and_assoc.trans (and_congr Iff.rfl and_comm)
    rw [he,hl]
    unfold c
    ring
  have hi := inner_law α (t-s) c p hc (F:=R s t)
    (fun Z => mv (measurableSet_singleton Z)) hv hf
  have ht := gap_events g hk hx hp ha hi
  simpa only [keep,X,C,Set.mem_ofPred_eq,and_assoc] using ht

end TetrominoDeposition.Cell
