/-
Le Chen. Interpolating the suffix penalty and choosing the two-cut constants. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {k K u s l D ξ t z β : ℝ}

/-- Outside the upper and lower tail events, interpolate each path
between its unpenalized value and its value at the full penalty. -/
lemma cut_penalty (ht : X.Tails k K u s l D ξ) (hs : 0 ≤ s) (hl : 0 < l) (hD : 0 < D)
    (hp : 0 ≤ t) (hz : 1 ≤ z) (hβ : β ∈ Ioc (0:ℝ) (1/4)) (hk : X.KernelInput) :
    X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore t s u x 0 ω q ∧
      X.score t s u 0 ω + 4*β*z*D < q + β*l*|(x:ℝ)-ξ*s|} ≤ 2*K*Real.exp (-k*z) := by
  obtain ⟨hi,hj⟩ := ht (t+s) (le_add_of_nonneg_left hp) z hz
  have hu := hi 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD hl).le)
  have hd := hj s ⟨hs,le_rfl⟩
  rw [add_sub_cancel_right] at hd
  rw [mul_assoc 2 K, two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu hd))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω he
  obtain ⟨x,q,hq,heq⟩ := he
  by_contra he'
  obtain ⟨h₁,h₂⟩ := not_or.mp he'
  have hlow : s*X.speed u - X.score t s u 0 ω ≤ z*D := le_of_not_gt h₂
  have hhigh : q - s*X.speed u + l/2 * |(x:ℝ)-ξ*s| ≤ z*D := by
    refine le_of_not_gt fun h => h₁ ⟨s,⟨hs,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,x,q,?_,?_⟩
    · rwa [add_sub_cancel_right]
    · rwa [Int.cast_zero, sub_zero]
  have hb : 0 ≤ 1-2*β := by linarith only [hβ.2]
  linarith only [heq, mul_le_mul_of_nonneg_left (hq.le_score hω.1 hω.2) hb,
    mul_le_mul_of_nonneg_left hlow hβ.1.le, mul_le_mul_of_nonneg_left hhigh hβ.1.le]

lemma cut_parameters {ρ k K V : ℝ}
    (hρ : 0 < ρ) (hk : 0 < k) (hK : 0 < K) (hV : 0 < V) :
    ∃ d ε z β : ℝ, 0 < d ∧ 0 < ε ∧ 1 ≤ z ∧ β ∈ Ioc (0:ℝ) (1/4) ∧
      2*d+32*V*Real.sqrt ε ≤ ρ ∧ 4*β*z ≤ d/3 ∧ 2*K*Real.exp (-k*z) ≤ ε/3 := by
  let d := ρ/4
  let ε := (ρ/(64*V))^2
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < ε := by unfold ε; positivity
  let z := 1 + (6*K/ε)/k
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hz
  let β := min (1/4) (d/(12*z))
  have hb : β ∈ Ioc (0:ℝ) (1/4) := ⟨by unfold β; positivity, min_le_left _ _⟩
  refine ⟨d,ε,z,β,hd,he,hz,hb,?_,?_,?_⟩
  · have hv : 32*V*Real.sqrt ε = ρ/2 := by
      unfold ε
      rw [Real.sqrt_sq (by positivity)]
      field_simp
      norm_num
    unfold d
    linarith only [hv]
  · have h : β ≤ d/(12*z) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 12*z)).mp h]
  have h : 6*K/ε ≤ Real.exp (k*z) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold z
    rw [mul_add, mul_div_cancel₀ _ hk.ne']
    linarith only [hk]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [(div_le_iff₀ he).mp h]

end TetrominoDeposition.Ages.Diagram
