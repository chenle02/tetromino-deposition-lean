/-
Le Chen. P:sh-chord B2. Summing the costs and the failure probabilities of the levels. Adapted
from Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

lemma shortfall_sum {C : ℝ} (hC : 0 ≤ C) (v T : ℝ) {r : Time} (hr : 0 < (r:ℝ)) {J : ℕ}
    (hJ : (1:ℝ) ≤ J) (I : ℕ) {Sg : ℝ}
    (hSb : ∑ i ∈ range I, ((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ Sg) :
    ∑ i ∈ range I, (nnJ J i : ℝ) * (C * scale μ P N B v T (lev r J i)) ≤
      C * J * scale μ P N B v T r * Sg := by
  have hKh : 1 ≤ K μ P N B v T := le_max_left _ _
  have hM : 0 ≤ scale μ P N B v T r :=
    mul_nonneg (zero_le_one.trans hKh) (Real.rpow_nonneg hr.le _)
  have hterm : ∀ i ∈ range I, (nnJ J i : ℝ) * (C * scale μ P N B v T (lev r J i)) ≤
      C * J * scale μ P N B v T r * (((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) := by
    intro i _
    have hl : (lev r J i : ℝ) ≤ r * (1 / 2) ^ i := by
      rw [lev_coe, one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : (0:ℝ) < (r:ℝ) * 2 ^ i := by positivity
      nlinarith
    have hb := Edge.Mr_le_of (K μ P N B v T) r (lev r J i) (by linarith) hr.le
      (NNReal.coe_nonneg _) hl
    have e2 : scale μ P N B v T (lev r J i) = K μ P N B v T * (lev r J i : ℝ) ^ Edge.ae := rfl
    have e3 : scale μ P N B v T r = K μ P N B v T * (r : ℝ) ^ Edge.ae := rfl
    rw [e2, e3]
    simp only [nnJ]; push_cast
    have hJ0' : (0:ℝ) ≤ J * ((i:ℝ) + 1) ^ 2 * C := by positivity
    calc (J:ℝ) * ((i:ℝ) + 1) ^ 2 * (C * (K μ P N B v T * (lev r J i : ℝ) ^ Edge.ae))
        = J * ((i:ℝ) + 1) ^ 2 * C * (K μ P N B v T * (lev r J i : ℝ) ^ Edge.ae) := by ring
      _ ≤ J * ((i:ℝ) + 1) ^ 2 * C *
          (K μ P N B v T * (r:ℝ) ^ Edge.ae * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) :=
          mul_le_mul_of_nonneg_left hb hJ0'
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hSb (by positivity)

def mass (C S η : ℝ) (J : ℕ) := 4*C*J*S/η + 1

lemma mass_pos (hC : 0 < C) {S : ℝ} (hS : 0 ≤ S) (hη : 0 < η) (J : ℕ) :
    0 < mass C S η J := by
  unfold mass
  positivity

lemma markov (hC : 0 < C) {S : ℝ} (hη : 0 < η) (hJ : (1:ℝ) ≤ J)
    (hs : ∀ k : ℕ, ∑ i ∈ range k, ((i:ℝ)+1)^2 * ((1/2:ℝ)^(1/16:ℝ))^i ≤ S)
    (hr : 1 ≤ (t:ℝ)) (v T : ℝ) (I : ℕ) :
    (∑ i ∈ range I, (nnJ J i:ℝ≥0∞) *
      ENNReal.ofReal (C * scale μ P N B v T (lev t J i))) /
        ENNReal.ofReal (mass C S η J * scale μ P N B v T t) ≤ ENNReal.ofReal (η/4) := by
  have hk : 1 ≤ K μ P N B v T := le_max_left _ _
  have hn (i) : 0 ≤ scale μ P N B v T (lev t J i) :=
    mul_nonneg (zero_le_one.trans hk) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hnn : ∀ i ∈ range I, 0 ≤ (nnJ J i:ℝ) * (C * scale μ P N B v T (lev t J i)) :=
    fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (hn i))
  have hM : 0 < scale μ P N B v T t := zero_lt_one.trans_le (Boxes.scale_one hr)
  have hS : 0 ≤ S := by simpa using hs 0
  have hm := mass_pos hC hS hη J
  simp_rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn,← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  refine (shortfall_sum hC.le v T (zero_lt_one.trans_le hr) hJ I (hs I)).trans ?_
  unfold mass
  field_simp
  nlinarith

lemma misses {Q : ℝ} (hQ : 0 < Q) (hd : 0 < d) (hη : 0 < η) (hJ : 0 < J)
    (hsize : 4*Q / ((d/32)^2*η) ≤ J) (I : ℕ) :
    ∑ i ∈ range I, ENNReal.ofReal (Q / ((d/32)^2 * nnJ J i)) ≤ ENNReal.ofReal (η/2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg hQ.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he (i : ℕ) : Q / ((d/32)^2 * nnJ J i) =
      Q / ((d/32)^2 * J) * (1 / ((i:ℝ) + 1)^2) := by
    unfold nnJ
    push_cast
    field_simp
  simp_rw [he,← mul_sum]
  have ht : (∑ i ∈ range I, 1 / ((i:ℝ) + 1)^2) ≤ 2 :=
    (Edge.sum_inv_sq I).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Q / ((d/32)^2 * J))).trans ?_
  rw [div_le_iff₀ (by positivity)] at hsize
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end TetrominoDeposition.Sh.ChordEdge.Joining
