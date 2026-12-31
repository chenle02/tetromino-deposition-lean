/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowUnion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t a : Time} {v ε β d δ : ℝ} {T : ℕ} {m : ℕ} {x y : ℤ} {g : Mark}

open scoped Topology

def connectionError (δ d β : ℝ) (T : ℕ) : ℝ :=
  δ * T * Real.exp (d - (d*β-δ)*T)

lemma one_decay (hd : 0 < d) (hδ : 0 < δ) {j T : ℕ} (hj : j < ⌊δ*T⌋₊) (β : ℝ) :
    Real.exp ((j : ℝ) - d * ⌊β*T⌋₊) ≤ Real.exp (d-(d*β-δ)*T) := by
  have h₁ := (show (j : ℝ) ≤ ⌊δ*T⌋₊ by exact_mod_cast hj.le).trans (width_le hδ.le T)
  have h₂ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (β*T)).le hd.le
  rw [Real.exp_le_exp]
  linarith

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma failed_bound (hd : 0 < d)
    (hp : ∀ (a : Time) (m : ℕ) (x y : ℤ),
      P.real {ω | passage (N ω) (B ω) a (a+m) x y < 0} ≤
        Real.exp (|((x-y : ℤ) : ℝ)| - d*m))
    (hδ : 0 < δ) (β : ℝ) (side : EndFixed) (T : ℕ) :
    P.real (failedSites N B side β δ T) ≤ connectionError δ d β T := by
  unfold failedSites connectionError
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have e (j : ℕ) (hj : j ∈ Finset.range ⌊δ*T⌋₊) :
      P.real (badMove N B side T ⌊β*T⌋₊ j) ≤ Real.exp (d-(d*β-δ)*T) := by
    refine (hp (reserveStart side T) _ (side.start 0 j) (side.finish 0 j)).trans ?_
    rw [displacement]
    exact one_decay hd hδ (Finset.mem_range.mp hj) β
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (width_le hδ.le T) (Real.exp_pos _).le

end TetrominoDeposition.Cell
