/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.WordBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma one_mass (hd : exactDepth n) (hst : s ≤ t) {p : List ℤ × ℤ × ℤ}
    (hp : p ∈ routes n (marks b) s t y) {u U a : ℝ} (hu : |u| ≤ U) (ha : 0 ≤ a) :
    pathMass y u a p ≤ Real.exp (a * (2+U) * cellSearch n s t y) := by
  have hU := (abs_nonneg u).trans hu
  obtain ⟨hx,hq,hl⟩ := cell_size hp
  have hd' : (p.1.length:ℝ) ≤ cellSearch n s t y := Nat.cast_le.mpr (short_route hd hst hp)
  have hx' : |(p.2.1:ℝ) - y| ≤ (p.1.length:ℝ) := by exact_mod_cast hx
  have hq' : |(p.2.2:ℝ)| ≤ (p.1.length:ℝ) := by
    rw [abs_of_nonneg (show (0:ℝ) ≤ p.2.2 by exact_mod_cast hq)]
    exact_mod_cast hl
  unfold pathMass
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  have hb := abs_add_le (p.2.2:ℝ) (u*((p.2.1:ℝ)-y))
  rw [abs_mul] at hb
  linarith [mul_le_mul hu (hx'.trans hd') (abs_nonneg _) hU]

lemma word_exp (k : ℕ) : ((4:ℝ)^k) ≤ Real.exp (3 * k) := by
  have he : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  rw [mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) he _

lemma total_mass (hd : exactDepth n) (hst : s ≤ t) {u U a : ℝ} (hu : |u| ≤ U)
    (ha : 0 ≤ a) {F : Finset (List ℤ × ℤ × ℤ)}
    (hf : (F : Set _) ⊆ routes n (marks b) s t y) :
    ∑ p ∈ F, pathMass y u a p ≤ Real.exp ((3 + a*(2+U)) * cellSearch n s t y) := by
  refine (Finset.sum_le_sum fun _ hp => one_mass hd hst (hf hp) hu ha).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,add_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans _ (word_exp _)
  exact_mod_cast cardinal_routes hd hst hf

end TetrominoDeposition.Cell
