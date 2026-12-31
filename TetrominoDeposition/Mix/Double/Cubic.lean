/-
Le Chen. L:mix-double: three-offer comparisons determine the cubic
moments, along a family of pairs of laws. Only the rates in the time are new here, the
comparison at one time is that of the one-fraction proof. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Family
public import TetrominoDeposition.Endgame.DoubleMomentsCovariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset

namespace TetrominoDeposition.Mix.Double

open Endgame.Three (Point offer Matched Small majorant poly poly_int mesh_exists cov_bound)

variable {ι : Type*} {l : Filter ι} {T : ι → ℕ} {P Q : ι → Measure Point} {ε e A : ℝ}

/-- Moments of the normalized triples. The constant may depend on the order. -/
def Moments (l : Filter ι) (T : ι → ℕ) (P : ι → Measure Point) (ε : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in l, ∀ i : Fin 3,
    Integrable (fun x : Point => |x i| ^ q) (P t) ∧
    (∫ x : Point, |x i| ^ q ∂P t) ≤ A * (T t : ℝ) ^ ((q : ℝ) * (ε / 2))

lemma small_eventually (hT : ∀ᶠ t in l, 1 ≤ T t) (he : 0 < ε) (hp : Moments l T P ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in l, Small (P t) (B * (T t : ℝ)^ε) := by
  obtain ⟨a, ha, h₁⟩ := hp 1 le_rfl
  obtain ⟨b, hb, h₂⟩ := hp 2 (by decide)
  refine ⟨a+b, by positivity, ?_⟩
  filter_upwards [h₁,h₂,hT] with t h₁ h₂ ht
  have ht' : 1 ≤ (T t : ℝ) := by exact_mod_cast ht
  intro i
  specialize h₁ i
  specialize h₂ i
  simp only [pow_one, Nat.cast_one, one_mul] at h₁
  simp only [sq_abs, Nat.cast_ofNat, show 2 * (ε / 2) = ε by ring] at h₂
  refine ⟨h₁.1.mono' (continuous_apply i).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le), ?_, h₂.1, ?_⟩
  · refine abs_integral_le_integral_abs.trans (h₁.2.trans ?_)
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le ht' (by linarith))
      (by positivity) (by positivity)
  · exact h₂.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma tail_eventually (hT : ∀ᶠ t in l, 1 ≤ T t) (hp : Moments l T P ε) (m : ℕ)
    (hm : e ≤ (m : ℝ) * ε) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in l,
      Integrable (majorant ((T t : ℝ)^(2*ε)) m) (P t) ∧
      (∫ x, majorant ((T t : ℝ)^(2*ε)) m x ∂P t) ≤ A * (T t : ℝ)^(4*ε-e) := by
  obtain ⟨a, ha, hh⟩ := hp (m+3) (by omega)
  refine ⟨3*a, by positivity, ?_⟩
  filter_upwards [hh,hT] with t h ht
  have ht' : 1 ≤ (T t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T t : ℝ) := by linarith
  have hi (i) (_ : i ∈ (univ : Finset (Fin 3))) := (h i).1
  unfold majorant
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  have hb := sum_le_sum (s := univ) fun i _ => (h i).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hb
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast ht0.le, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub ht0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le ht'
  push_cast
  nlinarith [show 0 ≤ (m : ℝ) * ε by positivity]

variable [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Q t)]

lemma matched_eventually (hT : ∀ᶠ t in l, 1 ≤ T t) (he : 0 < ε)
    (hp : Moments l T P ε) (hq : Moments l T Q ε) (ha : 0 < A)
    (ho : ∀ᶠ t in l, ∀ z, |(∫ x, offer z x ∂P t) - (∫ x, offer z x ∂Q t)| ≤
      A * (T t : ℝ)^(-e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l, ∀ s : List (Fin 3), s.length ≤ 3 →
      Matched (P t) (Q t) (C * (T t : ℝ)^(4*ε-e)) (poly s) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (e / ε)
  have hm' := (div_le_iff₀ he).mp hm
  obtain ⟨a,ha',hta⟩ := tail_eventually hT hp m hm' he
  obtain ⟨b,hb',htb⟩ := tail_eventually hT hq m hm' he
  obtain ⟨_,_,hpa⟩ := small_eventually hT he hp
  obtain ⟨_,_,hqb⟩ := small_eventually hT he hq
  refine ⟨500*A + 126*(a+b), by positivity, ?_⟩
  filter_upwards [hta,htb,hpa,hqb,ho,hT] with t h₁ h₂ h₃ h₄ h₅ ht
  have ht' : 1 ≤ (T t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T t : ℝ) := by linarith
  have hl := Real.one_le_rpow ht' (by positivity : 0 ≤ 2*ε)
  obtain ⟨g,hg,hd⟩ := mesh_exists hl (show 0 < A * (T t : ℝ)^(-e) by positivity)
  rw [← hg] at h₁ h₂
  intro s hs
  refine ⟨poly_int g.large h₁.1 s hs, poly_int g.large h₂.1 s hs, ?_⟩
  have hh := g.moment_gap (fun i => (h₃ i).1) (fun i => (h₄ i).1)
    h₁.1 h₂.1 hd h₅ s hs
  refine hh.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (by norm_num : (0:ℝ) ≤ 126))).trans_eq ?_)
  have hw : g.L^2 * (T t : ℝ)^(-e) = (T t : ℝ)^(4*ε-e) := by
    rw [hg, show 4*ε-e = (2*ε)*(↑(2:ℕ) : ℝ) + (-e) by push_cast; ring,
      Real.rpow_add ht0, Real.rpow_mul_natCast ht0.le]
  linear_combination 500 * A * hw

/-- One constant for the covariances of all pairs with a large time. -/
theorem cubic_compared (hT : ∀ᶠ t in l, 1 ≤ T t) (he : 0 < ε)
    (hp : Moments l T P ε) (hq : Moments l T Q ε) (ha : 0 < A)
    (ho : ∀ᶠ t in l, ∀ z, |(∫ x, offer z x ∂P t) - (∫ x, offer z x ∂Q t)| ≤
      A * (T t : ℝ)^(-e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l,
      |Endgame.Three.cov (P t) - Endgame.Three.cov (Q t)| ≤ C * (T t : ℝ)^(5*ε-e) := by
  obtain ⟨C,hc,h⟩ := matched_eventually hT he hp hq ha ho
  obtain ⟨a,ha',h₁⟩ := small_eventually hT he hp
  obtain ⟨b,hb',h₂⟩ := small_eventually hT he hq
  let B := max a b
  have hb : 0 < B := ha'.trans_le (le_max_left _ _)
  refine ⟨4*C + 8*B*C, by positivity, ?_⟩
  filter_upwards [h,h₁,h₂,hT] with t ht hp' hq' ht1
  have ht' : 1 ≤ (T t : ℝ) := by exact_mod_cast ht1
  have ht0 : 0 < (T t : ℝ) := by linarith
  have lift {R : Measure Point} {d : ℝ} (hd : d ≤ B) (hr : Small R (d*(T t : ℝ)^ε)) :
      Small R (B*(T t : ℝ)^ε) := by
    have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (T t : ℝ)^ε)
    exact fun i => ⟨(hr i).1, (hr i).2.1.trans hle, (hr i).2.2.1, (hr i).2.2.2.trans hle⟩
  refine (cov_bound (lift (le_max_left a b) hp') (lift (le_max_right a b) hq')
    (by positivity) ht).trans ?_
  have hw : (T t : ℝ)^(5*ε-e) = (T t : ℝ)^ε * (T t : ℝ)^(4*ε-e) := by
    rw [← Real.rpow_add ht0, show ε+(4*ε-e) = 5*ε-e by ring]
  have hm := Real.rpow_le_rpow_of_exponent_le ht' (show 4*ε-e ≤ 5*ε-e by linarith)
  rw [hw] at hm ⊢
  linarith [mul_le_mul_of_nonneg_left hm hc.le]

end TetrominoDeposition.Mix.Double
