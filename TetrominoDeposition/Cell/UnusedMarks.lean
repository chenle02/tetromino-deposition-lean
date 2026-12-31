/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.PrefixMarks
public import TetrominoDeposition.Cell.Products

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

omit [IsProbabilityMeasure P] in
lemma unused_law (h : Inputs μ P N B) (c : ℤ → ℕ) :
    IdentDistrib (unused c ∘ B) B P P := by
  obtain ⟨_,mb,_,hi,hl⟩ := h
  exact independent_family (hi.precomp (unused_inj c)) hi (fun _ => mb.eval)
    (fun _ => mb.eval) fun i => (hl _).map_eq.trans (hl i).map_eq.symm

omit [IsProbabilityMeasure P] in
lemma unused_independent (h : Inputs μ P N B) (c : ℤ → ℕ) :
    IndepFun (consumed c ∘ B) (unused c ∘ B) P := by
  let S : Set (ℤ × ℕ) := {p | p.2 < c p.1}
  let past (v : S → Mark) : Marks := fun p =>
    if hp : p.2 < c p.1 then v ⟨p,hp⟩ else (19,false)
  let next (v : (↥(Sᶜ : Set (ℤ × ℕ))) → Mark) : Marks := fun p =>
    v ⟨unusedIndex c p,Nat.not_lt.mpr (Nat.le_add_right _ _)⟩
  have m : Measurable past := by
    refine Measurable.of_eval fun p => ?_
    unfold past
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have e : Measurable next := Measurable.of_eval fun _ => measurable_pi_apply _
  have h₁ := (h.2.2.2.1.indepFun_set S Sᶜ disjoint_compl_right
    (fun _ => h.2.1.eval)).comp m e
  refine h₁.congr (Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  funext p
  simp only [comp_apply,past,consumed]
  split <;> rfl

end TetrominoDeposition.Cell
