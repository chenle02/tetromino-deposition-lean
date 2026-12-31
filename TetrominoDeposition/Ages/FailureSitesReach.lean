/-
Le Chen. A cubic bound for the square root of a fixed-site search probability. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Ages.ScoreInput
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {c C : ℝ}

private lemma failure_exp (hc : 0 < c) (hC : 0 < C) {t : ℝ} (ht : 0 ≤ t) :
    t^3 * Real.sqrt (C * Real.exp (-c*(t/2))) ≤ 384*Real.sqrt C/c^3 := by
  have he : (c*t/4)^3/6 ≤ Real.exp (c*t/4) := by
    simpa only [show (3:ℕ).factorial = 6 from rfl,Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp (c*t/4) (by positivity) 3
  rw [Real.sqrt_mul hC.le,← Real.exp_half,show -c*(t/2)/2 = -(c*t/4) by ring,
    Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc 3)]
  linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg C)]

lemma failure_search {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a z T u : ℝ}
    (hk : X.KernelInput) (hs : X.ScoreBounds a c C) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hC : 0 < C) {x y : ℤ} (hxy : 2*(C*(1+T)+|(y:ℝ)|) < |(x:ℝ)|) :
    X.law.real {ω | ∃ q, X.HasScore z T u x y ω q} ≤ C*Real.exp (-c*(|(x:ℝ)|/2)) := by
  have he := slab_test_law hk hz hT u (x-y) y (fun _ => True)
  simp only [sub_add_cancel,and_true] at he
  rw [he]
  have ht : C*(1+T) ≤ |(x:ℝ)|/2 := by linarith only [hxy,abs_nonneg (y:ℝ)]
  refine le_trans ?_ (hs.2 T hT _ ht)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨q,hq⟩
  refine ⟨x-y,_,hq.tilt 0,Or.inl ?_⟩
  have hd := abs_add_le ((x:ℝ)-y) y
  rw [sub_add_cancel] at hd
  rw [Int.cast_sub]
  linarith only [hd,hxy,mul_pos hC (add_pos_of_pos_of_nonneg zero_lt_one hT)]

lemma failure_reach (hc : 0 < c) (hC : 0 < C) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {T z u : ℝ},
      X.KernelInput → X.ScoreBounds a c C → 0 ≤ T → 0 ≤ z → ∀ x y : ℤ,
        |(x:ℝ)|^3 * Real.sqrt (X.law.real {ω | ∃ q, X.HasScore z T u x y ω q}) ≤
          K*(1+T+|(y:ℝ)|)^3 := by
  let K := max ((2*(C+1))^3) (384*Real.sqrt C/c^3)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro Ω _ X T z u hk hs hT hz x y
  rcases le_or_gt |(x:ℝ)| (2*(C*(1+T)+|(y:ℝ)|)) with hxy | hxy
  · have hle : |(x:ℝ)| ≤ 2*(C+1)*(1+T+|(y:ℝ)|) := by
      linarith only [hxy,hT,mul_nonneg hC.le (abs_nonneg (y:ℝ))]
    refine (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr measureReal_le_one)).trans ?_
    refine (pow_le_pow_left₀ (abs_nonneg _) hle 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have htail := failure_search (u := u) hk hs hT hz hC hxy
  have hK' : 384*Real.sqrt C/c^3 ≤ K := le_max_right _ _
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) (by positivity)).trans
    ((failure_exp hc hC (abs_nonneg _)).trans (hK'.trans ?_))
  exact le_mul_of_one_le_right hK.le
    (one_le_pow₀ (by linarith only [hT,abs_nonneg (y:ℝ)]))

end TetrominoDeposition.Ages.Diagram
