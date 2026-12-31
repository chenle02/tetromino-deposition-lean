/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PairFactor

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

lemma gap_events [MeasurableSpace (List (Label L))] [MeasurableSingletonClass (List (Label L))]
    (g : MarkedClocks α P N B) (hc : MeasurableSet C) (hm : Measurable F)
    (hp : p i = true) (ha : ∀ z ∈ A ++ D, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor α h w) :
    P.real {ω | ω ∈ C ∧ ∃ e : Bool, F ω = A ++ (i,e)::(i,true)::D} =
      pairFactor α h (A.length+D.length) *
        P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A ++ D} := by
  let E := fun e : Bool => {ω | ω ∈ C ∧ F ω = A ++ (i,e)::(i,true)::D}
  have hE : {ω | ω ∈ C ∧ ∃ e : Bool, F ω = A ++ (i,e)::(i,true)::D} =
      E true ∪ E false := by
    ext ω
    constructor
    · rintro ⟨hc,e,he⟩
      cases e
      · exact Or.inr ⟨hc,he⟩
      · exact Or.inl ⟨hc,he⟩
    · rintro (⟨hc,he⟩|⟨hc,he⟩)
      · exact ⟨hc,true,he⟩
      · exact ⟨hc,false,he⟩
  have hd : Disjoint (E true) (E false) := by
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    have htf := List.append_cancel_left (h₁.2.symm.trans h₂.2)
    simp at htf
  have hem : MeasurableSet (E false) := hc.inter (hm (measurableSet_singleton _))
  have he (e : Bool) :
      P.real (E e) = c * listFactor α h (A ++ (i,e)::(i,true)::D) := by
    apply hl
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact (ha _ (List.mem_append_left _ hz)).1
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hp
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hp
    exact (ha _ (List.mem_append_right _ hz)).1
  rw [hE,measureReal_union hd hem,he,he]
  exact pair_identity _ _ _ _ _ _ _ (forget_reserved g hc hm hp ha hl)

end Competition

end TetrominoDeposition.Cell
