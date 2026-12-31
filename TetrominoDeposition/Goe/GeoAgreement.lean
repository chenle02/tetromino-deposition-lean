/-
Le Chen. T:goe-flat by the short route: exact agreement on rectangles, for output
and for input intervals.
-/
module

public import TetrominoDeposition.Goe.GeoCoupling
public import TetrominoDeposition.Goe.GeoMissed

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Agreement of two arrays that agree between two walls -/

lemma centred_split (w : Weights) (i r j : ℤ) {l M L : ℕ} (hl : l + M = L) :
    centred w i 0 l r + centred w r l M j < centred w i 0 L j →
      passage w i 0 l r + passage w r l M j < passage w i 0 L j := by
  subst hl
  intro h
  unfold centred at h
  push_cast at h
  have : (passage w i 0 l r : ℝ) + passage w r l M j < passage w i 0 (l + M) j := by linarith
  exact_mod_cast this

lemma same_scaled {w w' : Weights} {L : ℕ} {t β γ p q : ℤ} {r : ℝ} (ht : (L : ℤ) = 3 * t) (n : ℕ)
    (hp : β < p) (hq : q < γ)
    (agree : ∀ r n : ℤ, 0 < n → wall β n < r → r < wall γ n → w (r, n) = w' (r, n))
    (m₁ : Missed L t β p q r w) (m₂ : Missed L t γ p q r w) (m₃ : Missed L t β p q r w')
    (m₄ : Missed L t γ p q r w') {i j : ℤ} (hi : i ∈ Icc p q) (hj : j - t ∈ Icc p q)
    (hr : Reach i L j) (ho : |offset i L j| ≤ r) : scaled n w L i j = scaled n w' L i j := by
  have hi' : β < i ∧ i < γ := ⟨hp.trans_le hi.1, hi.2.trans_lt hq⟩
  have w₁ : wall β L < j := by have := hj.1; unfold wall; omega
  have w₂ : j < wall γ L := by have := hj.2; unfold wall; omega
  have e₁ := confined hi' agree L j hr w₁ w₂ fun l M hl r hr' a b => by
    rcases hr' with rfl | rfl
    · exact centred_split w _ _ _ hl (m₁ i j hi hj hr ho l M hl a b)
    · exact centred_split w _ _ _ hl (m₂ i j hi hj hr ho l M hl a b)
  have e₂ := confined hi' (fun r n h₁ h₂ h₃ => (agree r n h₁ h₂ h₃).symm) L j hr w₁ w₂
    fun l M hl r hr' a b => by
      rcases hr' with rfl | rfl
      · exact centred_split w' _ _ _ hl (m₃ i j hi hj hr ho l M hl a b)
      · exact centred_split w' _ _ _ hl (m₄ i j hi hj hr ho l M hl a b)
  unfold scaled centred
  rw [le_antisymm e₁ e₂]

/-- The left wall and the right wall of the tube about [a, b], at the scale m. -/
def leftWall (a η : ℝ) (m : ℕ) : ℤ := ⌊(a - η) * unit m⌋
def rightWall (b η : ℝ) (m : ℕ) : ℤ := ⌈(b + η) * unit m⌉

/-- The pairs with both points near [a, b] and near each other. -/
def Region (a b d : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (a - d) (b + d) ∧ z.2 ∈ Icc (a - d) (b + d) ∧ |z.1 - z.2| ≤ d}

/-- The units at a dyadic duration, at all large scales. -/
lemma units_eventually {h : ℝ} (dy : IsDyadic h) (h₀ : 0 < h) (Y₀ : ℝ) :
    ∀ᶠ m in atTop, ∃ (t : ℤ) (Y : ℝ), Y₀ ≤ Y ∧ 1 ≤ Y ∧ (levels h m : ℤ) = 3 * t ∧
      (levels h m : ℝ) = Y ^ 3 ∧ (levels h m : ℝ) ^ (2 / 3 : ℝ) = Y ^ 2 ∧
      h ^ (2 / 3 : ℝ) * unit m = ell * Y ^ 2 := by
  have s₀ : 0 < h ^ (1 / 3 : ℝ) := by positivity
  filter_upwards [third_exact dy, levels_exact dy,
    (root_tendsto.const_mul_atTop s₀).eventually_ge_atTop (max Y₀ 1)] with m ⟨t, ht⟩ hL hY
  have n₀ : (0 : ℝ) ≤ scale m := by positivity
  have e : h ^ (1 / 3 : ℝ) * (scale m : ℝ) ^ (1 / 3 : ℝ) = (levels h m : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hL, Real.mul_rpow h₀.le n₀]
  refine ⟨t, (levels h m : ℝ) ^ (1 / 3 : ℝ), ?_, ?_, ht, (cube (by positivity)).symm,
    (square (by positivity)).symm, ?_⟩
  · rw [← e]; exact (le_max_left _ _).trans hY
  · rw [← e]; exact (le_max_right _ _).trans hY
  · rw [square (by positivity), hL, Real.mul_rpow h₀.le n₀, unit]; ring

/-- The labels near [a, b] and their distance from the two walls. -/
lemma walls_far {a b H U R d M Y : ℝ} (U₀ : 0 < U) (H₀ : 0 < H) (Y₂ : 1 ≤ Y ^ 2)
    (hU : H * U = ell * Y ^ 2) (hab : a ≤ b) (hb : b - a ≤ M * H) (hM : 1 ≤ M) (d₀ : 0 ≤ d)
    {β γ : ℤ} (βf : (β : ℝ) ≤ (a - 3 / 4 * R * H) * U) (γf : (b + 3 / 4 * R * H) * U ≤ γ) :
    ⌊(a - d * H) * U⌋ ≤ ⌊(b + d * H) * U⌋ + 1 ∧
    (∀ i ∈ Icc ⌊(a - d * H) * U⌋ (⌊(b + d * H) * U⌋ + 1),
      ((3 / 4 * R - d) * ell - 1) * Y ^ 2 ≤ (i : ℝ) - β) ∧
    (∀ i ∈ Icc ⌊(a - d * H) * U⌋ (⌊(b + d * H) * U⌋ + 1),
      ((3 / 4 * R - d) * ell - 1) * Y ^ 2 ≤ γ - (i : ℝ)) ∧
    ((⌊(b + d * H) * U⌋ + 1 : ℤ) : ℝ) - ⌊(a - d * H) * U⌋ ≤ (M + 2 * d + 2) * Y ^ 2 := by
  have l₀ := ell_pos
  have l₁ := ell_lt_one
  have pf := Int.lt_floor_add_one ((a - d * H) * U)
  have qf := Int.floor_le ((b + d * H) * U)
  have eU (s : ℝ) : s * H * U = s * ell * Y ^ 2 := by rw [mul_assoc, hU]; ring
  have dU := eU d
  have RU := eU (3 / 4 * R)
  have MU := eU M
  have bU := mul_le_mul_of_nonneg_right hb U₀.le
  rw [sub_mul] at bU βf pf
  rw [add_mul] at γf qf
  have ρY : ((3 / 4 * R - d) * ell - 1) * Y ^ 2 =
      3 / 4 * R * ell * Y ^ 2 - d * ell * Y ^ 2 - Y ^ 2 := by ring
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have dH : 0 ≤ d * H := by positivity
    have : (a - d * H) * U ≤ (b + d * H) * U :=
      mul_le_mul_of_nonneg_right (by linarith) U₀.le
    have := Int.floor_le_floor this
    omega
  · have : (⌊(a - d * H) * U⌋ : ℝ) ≤ i := by exact_mod_cast hi.1
    rw [sub_mul] at this
    linarith
  · have : (i : ℝ) ≤ ⌊(b + d * H) * U⌋ + 1 := by exact_mod_cast hi.2
    rw [add_mul] at this
    linarith
  · have h₁ : M * ell * Y ^ 2 ≤ M * Y ^ 2 := by
      have : 0 ≤ M * Y ^ 2 := by positivity
      nlinarith
    have h₂ : d * ell * Y ^ 2 ≤ d * Y ^ 2 := by
      have : 0 ≤ d * Y ^ 2 := by positivity
      nlinarith
    have e : (M + 2 * d + 2) * Y ^ 2 = M * Y ^ 2 + 2 * (d * Y ^ 2) + 2 * Y ^ 2 := by ring
    rw [e, sub_mul, add_mul]
    push_cast
    linarith

/-- The corners of a cell in the region are admissible labels. -/
lemma corners {a b H U d Y : ℝ} (U₀ : 0 < U) (hU : H * U = ell * Y ^ 2) (d₄ : 2 ≤ d)
    (Y₁ : 3 * (3 * d) ≤ Y) (Y₂ : 1 ≤ Y ^ 2) {L : ℕ} {t : ℤ} (tY : (t : ℝ) = Y ^ 3 / 3)
    (hL : (L : ℝ) = Y ^ 3) (hv : (L : ℝ) ^ (2 / 3 : ℝ) = Y ^ 2) {x y : ℝ}
    (hz : (x, y) ∈ Region a b (d * H)) {i j : ℤ} (hi : i = ⌊x * U⌋ ∨ i = ⌊x * U⌋ + 1)
    (hj : j = ⌊y * U⌋ + t ∨ j = ⌊y * U⌋ + t + 1) :
    i ∈ Icc ⌊(a - d * H) * U⌋ (⌊(b + d * H) * U⌋ + 1) ∧
    j - t ∈ Icc ⌊(a - d * H) * U⌋ (⌊(b + d * H) * U⌋ + 1) ∧ Reach i L j ∧
    |offset i L j| ≤ 3 * d := by
  have l₀ := ell_pos
  have l₁ := ell_lt_one
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, xy⟩ : (a - d * H ≤ x ∧ x ≤ b + d * H) ∧
    (a - d * H ≤ y ∧ y ≤ b + d * H) ∧ |x - y| ≤ d * H := hz
  have mx₁ := Int.floor_le_floor (mul_le_mul_of_nonneg_right x₁ U₀.le)
  have mx₂ := Int.floor_le_floor (mul_le_mul_of_nonneg_right x₂ U₀.le)
  have my₁ := Int.floor_le_floor (mul_le_mul_of_nonneg_right y₁ U₀.le)
  have my₂ := Int.floor_le_floor (mul_le_mul_of_nonneg_right y₂ U₀.le)
  have xy' := abs_le.1 xy
  have xy₁ := mul_le_mul_of_nonneg_right xy'.1 U₀.le
  have xy₂ := mul_le_mul_of_nonneg_right xy'.2 U₀.le
  have dU : d * H * U = d * ell * Y ^ 2 := by rw [mul_assoc, hU]; ring
  rw [neg_mul, sub_mul, dU] at xy₁
  rw [sub_mul, dU] at xy₂
  have fx := Int.floor_le (x * U)
  have fx' := Int.lt_floor_add_one (x * U)
  have fy := Int.floor_le (y * U)
  have fy' := Int.lt_floor_add_one (y * U)
  have i₁ : (⌊x * U⌋ : ℝ) ≤ i ∧ (i : ℝ) ≤ ⌊x * U⌋ + 1 := by
    rcases hi with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have j₁ : (⌊y * U⌋ : ℝ) + t ≤ j ∧ (j : ℝ) ≤ ⌊y * U⌋ + t + 1 := by
    rcases hj with rfl | rfl <;> push_cast <;> constructor <;> linarith
  have dl : d * ell * Y ^ 2 ≤ d * Y ^ 2 := by
    have : 0 ≤ d * Y ^ 2 := by positivity
    nlinarith
  have dY : 2 ≤ d * Y ^ 2 := by nlinarith
  have near : |(j : ℝ) - i - t| ≤ 3 * d * Y ^ 2 :=
    abs_le.2 ⟨by linarith [j₁.1, i₁.2], by linarith [j₁.2, i₁.1]⟩
  have near' := abs_le.1 near
  have tb : 3 * d * Y ^ 2 ≤ t := by
    rw [tY]
    have := mul_le_mul_of_nonneg_right Y₁ (by positivity : 0 ≤ Y ^ 2)
    have e : Y ^ 3 = Y * Y ^ 2 := by ring
    rw [e]
    linarith
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases hi with rfl | rfl <;> constructor <;> omega
  · rcases hj with rfl | rfl <;> constructor <;> omega
  · have : (i : ℝ) ≤ j := by linarith [near'.1]
    exact_mod_cast this
  · have : (j : ℝ) ≤ i + (L : ℝ) := by rw [hL]; linarith [near'.2]
    exact_mod_cast this
  · rw [offset, hv, abs_div, abs_of_pos (by linarith : 0 < Y ^ 2),
      div_le_iff₀ (by linarith), show (L : ℝ) / 3 = t by rw [tY, hL]]
    exact near

/-- Agreement of the fields, from the four missed walls. -/
lemma cell_agree {a b h d Y : ℝ} {m : ℕ} {t β γ : ℤ} (d₄ : 2 ≤ d) (Y₁ : 3 * (3 * d) ≤ Y)
    (Y₂ : 1 ≤ Y ^ 2) (ht : (levels h m : ℤ) = 3 * t) (hL : (levels h m : ℝ) = Y ^ 3)
    (hv : (levels h m : ℝ) ^ (2 / 3 : ℝ) = Y ^ 2)
    (hU : h ^ (2 / 3 : ℝ) * unit m = ell * Y ^ 2) {w w' : Weights}
    (hp : β < ⌊(a - d * h ^ (2 / 3 : ℝ)) * unit m⌋)
    (hq : ⌊(b + d * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1 < γ)
    (agree : ∀ r n : ℤ, wall β n < r → r < wall γ n → w (r, n) = w' (r, n))
    (m₁ : Missed (levels h m) t β ⌊(a - d * h ^ (2 / 3 : ℝ)) * unit m⌋
      (⌊(b + d * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1) (3 * d) w)
    (m₂ : Missed (levels h m) t γ ⌊(a - d * h ^ (2 / 3 : ℝ)) * unit m⌋
      (⌊(b + d * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1) (3 * d) w)
    (m₃ : Missed (levels h m) t β ⌊(a - d * h ^ (2 / 3 : ℝ)) * unit m⌋
      (⌊(b + d * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1) (3 * d) w')
    (m₄ : Missed (levels h m) t γ ⌊(a - d * h ^ (2 / 3 : ℝ)) * unit m⌋
      (⌊(b + d * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1) (3 * d) w')
    {x y : ℝ} (hz : (x, y) ∈ Region a b (d * h ^ (2 / 3 : ℝ))) :
    cellField h m w x y = cellField h m w' x y := by
  have tY : (t : ℝ) = Y ^ 3 / 3 := by
    have : ((levels h m : ℤ) : ℝ) = ((3 * t : ℤ) : ℝ) := by rw [ht]
    push_cast at this
    linarith
  have ey : ⌊y * unit m + (levels h m : ℝ) / 3⌋ = ⌊y * unit m⌋ + t := by
    rw [show (levels h m : ℝ) / 3 = (t : ℝ) by rw [tY, hL], Int.floor_add_intCast]
  have corner (i j : ℤ) (hi : i = ⌊x * unit m⌋ ∨ i = ⌊x * unit m⌋ + 1)
      (hj : j = ⌊y * unit m⌋ + t ∨ j = ⌊y * unit m⌋ + t + 1) :
      scaled (scale m) w (levels h m) i j = scaled (scale m) w' (levels h m) i j := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := corners (unit_pos m) hU d₄ Y₁ Y₂ tY hL hv hz hi hj
    exact same_scaled ht (scale m) hp hq (fun r n _ => agree r n) m₁ m₂ m₃ m₄ h₁ h₂ h₃ h₄
  unfold cellField twoLinear oneLinear
  rw [ey]
  beta_reduce
  rw [corner _ _ (.inl rfl) (.inl rfl), corner _ _ (.inl rfl) (.inr rfl),
    corner _ _ (.inr rfl) (.inl rfl), corner _ _ (.inr rfl) (.inr rfl)]

/-- The choice of the constants. -/
lemma numbers {c K : ℝ} (c₀ : 0 < c) (K₀ : 0 < K) : ∃ κ R₀ : ℝ, 0 < κ ∧ 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R →
    2 ≤ √R ∧ 1 ≤ κ * R ^ 2 ∧ 1 < (3 / 4 * R - √R) * ell - 1 ∧
    K * (κ * R ^ 2 + (3 * √R) ^ 2) < c * ((3 / 4 * R - √R) * ell - 1 - 1) ^ 2 := by
  have l₀ := ell_pos
  set κ : ℝ := c * ell ^ 2 / (64 * K) with hκ
  have κ₀ : 0 < κ := by positivity
  have p₁ : 0 < 16 / ell := by positivity
  have p₂ : 0 < 576 * K / (c * ell ^ 2) := by positivity
  have p₃ : 0 < 1 / κ := by positivity
  refine ⟨κ, 16 + 16 / ell + 576 * K / (c * ell ^ 2) + 1 / κ, κ₀, by linarith, fun R hR => ?_⟩
  have R₁ : 16 ≤ R := by linarith
  have R₂ : 16 ≤ R * ell := by
    have : 16 / ell ≤ R := by linarith
    rwa [div_le_iff₀ l₀] at this
  have R₃ : 576 * K ≤ R * (c * ell ^ 2) := by
    have : 576 * K / (c * ell ^ 2) ≤ R := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  have R₄ : 1 ≤ κ * R := by
    have : 1 / κ ≤ R := by linarith
    rwa [div_le_iff₀' κ₀] at this
  have d₂ : √R ^ 2 = R := Real.sq_sqrt (by linarith)
  have d₄ : 4 ≤ √R := Real.le_sqrt_of_sq_le (by linarith)
  have dR : √R ≤ R / 4 := by nlinarith
  have dl := mul_le_mul_of_nonneg_right dR l₀.le
  have ρ₁ : R * ell / 4 ≤ (3 / 4 * R - √R) * ell - 1 - 1 := by linarith
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · have : κ * R ≤ κ * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) κ₀.le
    linarith
  · have h₁ : (R * ell / 4) ^ 2 ≤ ((3 / 4 * R - √R) * ell - 1 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ρ₁ 2
    have h₂ : K * (κ * R ^ 2) = c * ell ^ 2 * R ^ 2 / 64 := by rw [hκ]; field_simp
    have h₃ := mul_le_mul_of_nonneg_left R₃ (by linarith : 0 ≤ R)
    have h₄ := mul_le_mul_of_nonneg_left h₁ c₀.le
    have h₅ : 0 < c * ell ^ 2 * R ^ 2 := by positivity
    have h₆ : (3 * √R) ^ 2 = 9 * R := by rw [mul_pow, d₂]; norm_num
    have e₁ : c * (R * ell / 4) ^ 2 = c * ell ^ 2 * R ^ 2 / 16 := by ring
    have e₂ : R * (R * (c * ell ^ 2)) = c * ell ^ 2 * R ^ 2 := by ring
    rw [h₆, mul_add, h₂]
    linarith

theorem field_agree (hC : PassageComposition) (hP : PointTail) (hS : LatticeStrip) :
    ∃ κ K R₀ : ℝ, 0 < κ ∧ 0 < K ∧ 1 ≤ R₀ ∧ ∀ h M R a b : ℝ, IsDyadic h → 0 < h →
      1 ≤ M → R₀ ≤ R → a ≤ b → b - a ≤ M * h ^ (2 / 3 : ℝ) →
      ∀ᶠ m in atTop, ∀ (S : Type) [MeasurableSpace S] (ρ : Measure S) [IsProbabilityMeasure ρ]
        (v v' : S → Weights), FairWeights ρ v → FairWeights ρ v' →
        (∀ θ (r n : ℤ), wall (leftWall a (3 / 4 * R * h ^ (2 / 3 : ℝ)) m) n < r →
          r < wall (rightWall b (3 / 4 * R * h ^ (2 / 3 : ℝ)) m) n → v θ (r, n) = v' θ (r, n)) →
        ρ {θ | ¬ ∀ z ∈ Region a b (√R * h ^ (2 / 3 : ℝ)),
          cellField h m (v θ) z.1 z.2 = cellField h m (v' θ) z.1 z.2} ≤
            ENNReal.ofReal (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2))) := by
  obtain ⟨c, K, c₀, K₀, missed⟩ := wall_missed hC hP hS
  obtain ⟨κ, R₀, κ₀, hR₀, num⟩ := numbers c₀ K₀
  refine ⟨κ, 4 * K, R₀, κ₀, by positivity, hR₀, ?_⟩
  intro h M R a b dy h₀ hM hR hab hb
  obtain ⟨d₄, u₁, ρ₁, num⟩ := num R hR
  filter_upwards [units_eventually dy h₀ (3 * (3 * √R))] with m ⟨t, Y, Y₁, Y₂, ht, hL, hv, hU⟩
  intro S _ ρ _ v v' fv fv' agree
  have Y₃ : 1 ≤ Y ^ 2 := one_le_pow₀ Y₂
  have L₁ : 1 ≤ levels h m := by
    have : (1 : ℝ) ≤ levels h m := by rw [hL]; exact one_le_pow₀ Y₂
    exact_mod_cast this
  obtain ⟨pq, far₁, far₂, width⟩ := walls_far (d := √R)
    (β := leftWall a (3 / 4 * R * h ^ (2 / 3 : ℝ)) m)
    (γ := rightWall b (3 / 4 * R * h ^ (2 / 3 : ℝ)) m) (unit_pos m) (by positivity) Y₃ hU hab hb
    hM (by linarith) (Int.floor_le _) (Int.le_ceil _)
  generalize leftWall a (3 / 4 * R * h ^ (2 / 3 : ℝ)) m = β at *
  generalize rightWall b (3 / 4 * R * h ^ (2 / 3 : ℝ)) m = γ at *
  have key {w w' : Weights} (g : ∀ r n : ℤ, wall β n < r → r < wall γ n → w (r, n) = w' (r, n))
      (βp : β < ⌊(a - √R * h ^ (2 / 3 : ℝ)) * unit m⌋)
      (qγ : ⌊(b + √R * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1 < γ) := cell_agree (a := a) (b := b) (h := h)
    (d := √R) (w := w) (w' := w') d₄ Y₁ Y₃ ht hL hv hU βp qγ g
  generalize ⌊(a - √R * h ^ (2 / 3 : ℝ)) * unit m⌋ = p at *
  generalize ⌊(b + √R * h ^ (2 / 3 : ℝ)) * unit m⌋ + 1 = q at *
  generalize (3 / 4 * R - √R) * ell - 1 = s at *
  have s₀ : 0 < s * Y ^ 2 := by positivity
  have βp : β < p := by
    have := far₁ p ⟨le_rfl, pq⟩
    have : (β : ℝ) < p := by linarith
    exact_mod_cast this
  have qγ : q < γ := by
    have := far₂ q ⟨pq, le_rfl⟩
    have : (q : ℝ) < γ := by linarith
    exact_mod_cast this
  have w₁ : ((q : ℝ) - p) / (levels h m : ℝ) ^ (2 / 3 : ℝ) ≤ M + 2 * √R + 2 := by
    rwa [hv, div_le_iff₀ (by positivity)]
  have each (x : S → Weights) (fx : FairWeights ρ x) (δ : ℤ)
      (far : ∀ i ∈ Icc p q, s * Y ^ 2 ≤ |(i : ℝ) - δ|) :
      ρ {θ | ¬ Missed (levels h m) t δ p q (3 * √R) (x θ)} ≤
        ENNReal.ofReal (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2))) := by
    refine (missed S ρ x fx (levels h m) t δ p q (κ * R ^ 2) (3 * √R) s L₁ ht u₁ ρ₁.le pq
      (by rwa [hv]) num).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (by linarith) K₀.le
  have f₁ : ∀ i ∈ Icc p q, s * Y ^ 2 ≤ |(i : ℝ) - β| := fun i hi =>
    (far₁ i hi).trans (le_abs_self _)
  have f₂ : ∀ i ∈ Icc p q, s * Y ^ 2 ≤ |(i : ℝ) - γ| := fun i hi =>
    (far₂ i hi).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have sub : {θ | ¬ ∀ z ∈ Region a b (√R * h ^ (2 / 3 : ℝ)),
      cellField h m (v θ) z.1 z.2 = cellField h m (v' θ) z.1 z.2} ⊆
      ({θ | ¬ Missed (levels h m) t β p q (3 * √R) (v θ)} ∪
        {θ | ¬ Missed (levels h m) t γ p q (3 * √R) (v θ)}) ∪
        ({θ | ¬ Missed (levels h m) t β p q (3 * √R) (v' θ)} ∪
          {θ | ¬ Missed (levels h m) t γ p q (3 * √R) (v' θ)}) := by
    intro θ hθ
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨⟨m₁, m₂⟩, m₃, m₄⟩ := hn
    exact hθ fun z hz => key (agree θ) βp qγ m₁ m₂ m₃ m₄ hz
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  refine (add_le_add (add_le_add (each v fv β f₁) (each v fv γ f₂))
    (add_le_add (each v' fv' β f₁) (each v' fv' γ f₂))).trans ?_
  have nn : 0 ≤ K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2)) := by positivity
  rw [← ENNReal.ofReal_add nn nn, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Geo
end TetrominoDeposition.Goe
