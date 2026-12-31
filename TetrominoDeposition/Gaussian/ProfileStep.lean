/-
Le Chen. One step of the profile with the curvature read at the block origin. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Gaussian.StepBudget
public import TetrominoDeposition.Gaussian.LinearShare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {n l m j : ℕ} {I : Finset ℤ}
  {h τ C K B : ℝ}

def profileTerm (n l : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (c : ℝ)
    (j : ℕ) (X : Profile ℝ) :=
  blockOffer n τ I f c X (X (((j+1)*l:ℕ) : ℤ)) -
  blockOffer n τ I f c X (X ((j*l:ℕ) : ℤ)) -
  bend τ (leftMass n τ I f X) c * jumpAt n l ((j*l:ℕ) : ℤ) X ^ 2 / 2

lemma profile_step (hp : ProfileInput μ) (hw : WaveBound μ C) (hj : j < m)
    (hl : 1 ≤ l) (hh : 0 < h) (he : h = l/(n:ℝ))
    (ht : 0 < τ) (htu : τ ≤ 1) (hr : Real.sqrt (m*h) ≤ τ^3)
    (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ)
    (hb : AnchorBound μ n l ((j*l:ℕ):ℤ) I hI B) (hk : 2*B/h ≤ K*(h*τ)) :
    MeanBudget μ (profileTerm n l τ I f c j) ((K + 3*(1+C+C)) * (h*τ)) := by
  let x : ℤ := ((j*l:ℕ):ℤ)
  have hm : 1 ≤ m := by omega
  have hd : 1 ≤ m*l := Nat.mul_pos hm hl
  have hr' : Real.sqrt h ≤ τ^3 :=
    le_trans (Real.sqrt_le_sqrt (le_mul_of_one_le_left hh.le
      (show (1:ℝ) ≤ m by exact_mod_cast hm))) hr
  obtain ⟨L,hi,hb',hp'⟩ := linear_share hp ht hh hI hb f c
  refine wave_budget hw hl hd x hh ht hi (hb'.trans hk) ?_
  filter_upwards [hp.1] with X hX
  have hy : |jumpAt n l x X| ≤ wave l x X * Real.sqrt h := by
    rw [he]
    exact wave_bounds hl (Finset.mem_Icc.mpr (by omega) : (l:ℤ) ∈ radius l) X
  have hx : x ∈ radius (m*l) := by
    have := Nat.mul_le_mul_right l hj.le
    unfold x
    exact Finset.mem_Icc.mpr (by omega)
  have hz : |X x / Real.sqrt n| ≤ wave (m*l) 0 X * τ^3 := by
    have hv := wave_bounds (x := 0) (n := n) hd hx X
    rw [zero_add,hX,sub_zero,sqrt_block,← he] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left hr (wave_nonneg _ _ _))
  have hv := step_drift ht (leftMass_pos hI f X) htu hh hr'
    (wave_nonneg _ _ _) (wave_nonneg _ _ _) hy hz (hp' X)
  have heq : X x / Real.sqrt n + c + jumpAt n l x X =
      X (((j+1)*l:ℕ):ℤ) / Real.sqrt n + c := by
    rw [Nat.succ_mul, Nat.cast_add]
    unfold jumpAt x
    ring
  rw [heq] at hv
  exact hv

end TetrominoDeposition.Gaussian
