/-
Le Chen. The variance per step between bounds chosen before the law. T:mix-order, Book,
Chapter 19, L:mix-maxima. The proof of StepClosure with its constants written out.
-/
module

public import TetrominoDeposition.Gaussian.CommonTarget
public import TetrominoDeposition.Gaussian.StepClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Gaussian

open Graphical

lemma ProfileBounds.input {μ : Law} {c C : ℝ} (h : ProfileBounds μ c C) (hc : 0 < c)
    (hC : 0 < C) : ProfileInput μ :=
  ⟨h.1, h.2.1, h.2.2.1, c, C, hc, hC, h.2.2.2⟩

variable {μ : Law} [IsProbabilityMeasure μ] {c C : ℝ}

lemma energy_lower (h : ProfileBounds μ c C) (hc : 0 < c) (hC : 0 < C) {l : ℕ} (hl : 1 ≤ l) :
    c ^ 2 * (l:ℝ) ≤ energy μ l := by
  have hi := (energy_bounds (h.input hc hC)).1 l hl
  have h2 : MemLp (fun X : Profile ℝ => |X l|) 2 μ := by
    refine (memLp_two_iff_integrable_sq (h.2.1 (l:ℤ)).1.abs.aestronglyMeasurable).mpr ?_
    simpa only [sq_abs] using hi
  have hv := variance_nonneg (fun X : Profile ℝ => |X l|) μ
  rw [variance_eq_sub h2] at hv
  change 0 ≤ (∫ X : Profile ℝ, |X l|^2 ∂μ) - (∫ X : Profile ℝ, |X l| ∂μ)^2 at hv
  simp only [sq_abs] at hv
  rw [← Real.sq_sqrt (Nat.cast_nonneg l), ← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) (h.2.2.2 l hl).1 2).trans
    (sub_nonneg.mp hv)

/-- From the fourth moment: y² ≤ l + y⁴/l. -/
lemma energy_upper (h : ProfileBounds μ c C) (hc : 0 < c) (hC : 0 < C) {l : ℕ} (hl : 1 ≤ l) :
    energy μ l ≤ (1 + C) * (l:ℝ) := by
  have hi := (energy_bounds (h.input hc hC)).1 l hl
  have l0 : (0:ℝ) < l := Nat.cast_pos.mpr hl
  obtain ⟨ho, hb⟩ := (h.2.2.2 l hl).2 0
  have hj : Integrable (fun X => (l:ℝ) + oscillation l 0 X ^ 4 / l) μ :=
    (integrable_const _).add (ho.div_const _)
  have hle : ∀ᵐ (X : Profile ℝ) ∂μ, X l ^ 2 ≤ (l:ℝ) + oscillation l 0 X ^ 4 / l := by
    filter_upwards [h.1] with X hx
    have hr : (l:ℤ) ∈ radius l := Finset.mem_Icc.mpr (by omega)
    have hd : |X (0 + (l:ℤ)) - X 0| ≤ oscillation l 0 X :=
      Finset.le_sup' (fun i : ℤ => |X (0+i) - X 0|) hr
    rw [zero_add, hx, sub_zero] at hd
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    refine hs.trans ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ l0]
    nlinarith only [sq_nonneg (oscillation l 0 X ^ 2 - l), sq_nonneg (oscillation l 0 X),
      sq_nonneg (oscillation l 0 X ^ 2), l0]
  refine (integral_mono_ae hi hj hle).trans ?_
  rw [integral_add (integrable_const _) (ho.div_const _), integral_const, probReal_univ,
    one_smul, integral_div]
  have : (∫ X, oscillation l 0 X ^ 4 ∂μ) / l ≤ C * l := by
    rw [div_le_iff₀ l0]
    exact hb.trans_eq (by ring)
  linarith

lemma energy_near {δ K : ℝ} (h : ProfileBounds μ c C) (hc : 0 < c) (hC : 0 < C)
    (hm : MixedBound μ δ K) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    |energy μ (i+j) - energy μ i - energy μ j| ≤ 2 * K * ((i:ℝ)+j) ^ (1-δ) := by
  have hp := h.input hc hC
  let I : Finset ℤ := {-(i:ℤ)}
  have hI : I.Nonempty := Finset.singleton_nonempty _
  have hs : I ⊆ Finset.Icc (-((i+j:ℕ):ℤ)) 0 := by
    intro x hx
    have he : x = -(i:ℤ) := Finset.mem_singleton.mp hx
    exact Finset.mem_Icc.mpr (by omega)
  have he : offered I hI (fun _ => 0) = (fun X : Profile ℝ => X (-(i:ℤ))) := by
    funext X
    simp only [offered, I, Finset.sup'_singleton, add_zero]
  obtain ⟨hmix, hb⟩ := hm (i+j) j hj (Nat.le_add_left _ _) I hI hs (fun _ => 0)
  rw [he] at hmix hb
  rw [Nat.cast_add] at hb
  obtain ⟨hu, hn⟩ := energy_negative hp i hi
  have hv := (energy_bounds hp).1 j hj
  have hd : (∫ X : Profile ℝ, (X j - X (-(i:ℤ)))^2 ∂μ) = energy μ (i+j) := by
    simpa only [Nat.cast_add, neg_add_cancel_left] using
      (energy_shift hp (-(i:ℤ)) (i+j) (by omega)).2
  have e (X : Profile ℝ) : (X j - X (-(i:ℤ)))^2 =
      (X j ^ 2 + X (-(i:ℤ)) ^ 2) - 2 * (X j * X (-(i:ℤ))) := by ring
  have hx : energy μ (i+j) - energy μ i - energy μ j =
      -(2 * ∫ X : Profile ℝ, X j * X (-(i:ℤ)) ∂μ) := by
    rw [← hd, ← hn]
    unfold energy
    simp_rw [e]
    have hs : Integrable (fun X : Profile ℝ => X j ^ 2 + X (-(i:ℤ)) ^ 2) μ := hv.add hu
    rw [integral_sub hs (hmix.const_mul 2), integral_add hv hu, integral_const_mul]
    ring
  rw [hx, abs_neg, abs_mul, abs_of_pos (zero_lt_two : (0:ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

/-- The constant of the dyadic sum. -/
def dyadicRate (δ C : ℝ) : ℝ := C * (2:ℝ) ^ (1-δ) / 2 / (1 - (2:ℝ) ^ (-δ))

lemma dyadicRate_pos {δ : ℝ} (hd : 0 < δ) (hC : 0 < C) : 0 < dyadicRate δ C :=
  div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd)))

/-- A sequence with small additive error that converges per unit length converges at a
rate fixed by the error alone. -/
lemma dyadic_rate {v : ℕ → ℝ} {δ D : ℝ} (hd : 0 < δ)
    (ha : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → |v (i+j) - v i - v j| ≤ C * ((i:ℝ)+j) ^ (1-δ))
    (ht : Tendsto (fun l : ℕ => v l / l) atTop (𝓝 D)) {l : ℕ} (hl : 1 ≤ l) :
    |v l / l - D| ≤ dyadicRate δ C * (l:ℝ) ^ (-δ) := by
  let q := (2:ℝ) ^ (-δ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd)
  have l0 : (0:ℝ) < l := Nat.cast_pos.mpr hl
  let u := fun r : ℕ => v (2^r*l) / ((2^r*l : ℕ) : ℝ)
  have hu : Tendsto u atTop (𝓝 D) := ht.comp (tendsto_atTop_mono
    (fun r => (Nat.lt_two_pow_self (n := r)).le.trans (Nat.le_mul_of_pos_right _ hl)) tendsto_id)
  have hstep : ∀ r, dist (u r) (u (r+1)) ≤ (C * (2:ℝ) ^ (1-δ) / 2 * (l:ℝ) ^ (-δ)) * q ^ r := by
    intro r
    have k1 : 1 ≤ 2^r*l := Nat.mul_pos (pow_pos (by norm_num) _) hl
    have hk : ((2^r*l : ℕ):ℝ) ^ (-δ) = q ^ r * (l:ℝ) ^ (-δ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by positivity) l0.le,
        ← Real.rpow_natCast_mul zero_le_two, mul_comm (r:ℝ), Real.rpow_mul_natCast zero_le_two]
    have h := ha _ _ k1 k1
    have e : u (r+1) = v (2^r*l + 2^r*l) / (2 * ((2^r*l : ℕ):ℝ)) := by
      unfold u
      rw [show 2^(r+1)*l = 2^r*l + 2^r*l by rw [pow_succ]; ring, Nat.cast_add, two_mul]
    rw [Real.dist_eq, e]
    unfold u
    generalize 2^r*l = k at k1 hk h ⊢
    have k0 : (0:ℝ) < k := Nat.cast_pos.mpr k1
    rw [← two_mul (k:ℝ), Real.mul_rpow zero_le_two k0.le] at h
    have e2 : v k / k - v (k+k) / (2*k) = -((v (k+k) - v k - v k) / (2*k)) := by
      field_simp; ring
    have e3 : (k:ℝ) ^ (1-δ) = (k:ℝ) ^ (-δ) * k := by
      rw [← Real.rpow_add_one k0.ne']; congr 1; ring
    rw [e2, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*k),
      div_le_iff₀ (by positivity)]
    refine h.trans_eq ?_
    rw [e3, hk]
    ring
  have h := dist_le_of_le_geometric_of_tendsto₀ q _ hq hstep hu
  have h0 : u 0 = v l / l := by unfold u; rw [pow_zero, one_mul]
  rw [h0, Real.dist_eq] at h
  refine h.trans_eq ?_
  unfold dyadicRate
  ring

theorem commonVariance : CommonVariance := by
  intro δ hd hd' c C K hc hC hK
  refine ⟨⟨c^2, sq_nonneg c⟩, ⟨c^2 + (1+C), by positivity⟩, dyadicRate δ (2*K), ?_, ?_,
    dyadicRate_pos hd (by positivity), ?_⟩
  · exact (sq_pos_of_pos hc : 0 < c^2)
  · exact (le_add_of_nonneg_right (by positivity) : c^2 ≤ c^2 + (1+C))
  intro μ _ h hm
  have hp := h.input hc hC
  obtain ⟨D, -, V, -, hv⟩ := conditionalStepVariance μ δ hd hd' hp ⟨K, hK, hm⟩
  have ht : Tendsto (fun l : ℕ => energy μ l / l) atTop (𝓝 (D:ℝ)) := by
    have hz : Tendsto (fun l : ℕ => V * (l:ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul V
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ hz)
    filter_upwards [eventually_ge_atTop 1] with l hl
    rw [Real.dist_eq]
    exact (hv l hl).2
  have hlo : c^2 ≤ (D:ℝ) := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    rw [le_div_iff₀ (Nat.cast_pos.mpr hl)]
    exact energy_lower h hc hC hl
  have hhi : (D:ℝ) ≤ 1 + C := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    rw [div_le_iff₀ (Nat.cast_pos.mpr hl)]
    exact energy_upper h hc hC hl
  exact ⟨D, hlo, (hhi.trans (le_add_of_nonneg_left (sq_nonneg c)) : (D:ℝ) ≤ c^2 + (1+C)),
    fun l hl => ⟨(hv l hl).1, dyadic_rate hd (energy_near h hc hC hm) ht hl⟩⟩

end TetrominoDeposition.Gaussian
