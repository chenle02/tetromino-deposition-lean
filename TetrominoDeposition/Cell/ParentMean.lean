/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.BandIndicator

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma parent_flag_mem (hy : AEMeasurable Y₀ (P.prod P)) (b : Bool) (m z q : ℝ) :
    MemLp (parentFlag P Y₀ b m z q) 2 P := by
  have h := (second_cost hy b m z q).1.integral_prod_left
  refine MemLp.of_bound (pick_measurable.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    1 ?_
  exact Eventually.of_forall fun ω => by
    simp only [parentFlag,Function.comp_apply,pickHalf]
    split <;> simp

lemma parent_flag_values (P : Measure Ω) (Y : Ω × Ω → ℝ) (b : Bool)
    (m z q : ℝ) (ω : Ω) :
    parentFlag P Y b m z q ω = 0 ∨ parentFlag P Y b m z q ω = 1 := by
  simp only [parentFlag,Function.comp_apply,pickHalf]
  split <;> simp

lemma parent_mean (hy : IdentDistrib Y₀ F₀ (P.prod P) P)
    (b : Bool) (m z q : ℝ) :
    (∫ ω, parentFlag P Y₀ b m z q ω ∂P) ≤ 2*sideMass P F₀ b m ((1-2/q)*z) := by
  have ht := hy.comp (second_measurable b m z q)
  have h := (second_cost hy.aemeasurable_fst b m z q).1
  have he : (∫ ω, parentMass P Y₀ b m z q ω ∂P) = sideMass P F₀ b m ((1-2/q)*z) :=
    (integral_prod _ h).symm.trans (ht.integral_eq.trans (second_cost hy.aemeasurable_snd b m z q).2)
  rw [← he,← integral_const_mul]
  refine integral_mono ((parent_flag_mem hy.aemeasurable_fst b m z q).integrable one_le_two)
    (h.integral_prod_left.const_mul 2) ?_
  intro ω
  have hp : 0 ≤ parentMass P Y₀ b m z q ω := integral_nonneg fun _ => by
    unfold secondHit
    split <;> norm_num
  change pickHalf (parentMass P Y₀ b m z q ω) ≤ 2*parentMass P Y₀ b m z q ω
  unfold pickHalf
  split <;> linarith

end Chord

end TetrominoDeposition.Cell
