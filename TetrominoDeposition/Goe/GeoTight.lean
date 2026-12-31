/- Le Chen. T:goe-flat by the short route, step 2: the interpolated passages of one
duration are tight on each square, from the point tail and the spatial modulus. The proof uses
blocks, not moments and chaining. -/
module

public import TetrominoDeposition.Goe.GeoEstimateTarget
public import TetrominoDeposition.Goe.GeoField
public import TetrominoDeposition.Goe.GeoGlue
public import TetrominoDeposition.Goe.CompactTight

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The three events -/

/-- Two ends in one block, from one start in the window, differ by more than D. -/
def BadEnds (V D : ℝ) (L b : ℕ) (e : ℤ) (w : Weights) : Prop :=
  ∃ i j j' : ℤ, Reach i L j ∧ Reach i L j' ∧ |(i : ℝ) - (0 : ℤ)| ≤ V ∧
    |(e : ℝ) - (0 : ℤ) - L / 3| ≤ V ∧ j ∈ Icc e (e + b) ∧ j' ∈ Icc e (e + b) ∧
    D < |centred w i 0 L j - centred w i 0 L j'|

/-- Two starts in one block, to one end in the window, differ by more than D. -/
def BadStarts (V D : ℝ) (L b : ℕ) (e : ℤ) (w : Weights) : Prop :=
  ∃ i i' j : ℤ, Reach i L j ∧ Reach i' L j ∧ |(e : ℝ) - (0 : ℤ)| ≤ V ∧
    |(j : ℝ) - (0 : ℤ) - L / 3| ≤ V ∧ i ∈ Icc e (e + b) ∧ i' ∈ Icc e (e + b) ∧
    D < |centred w i 0 L j - centred w i' 0 L j|

/-- The unit of height at the scale m. -/
def height (m : ℕ) : ℝ := sigma * (scale m : ℝ) ^ (1 / 3 : ℝ)

lemma height_pos (m : ℕ) : 0 < height m := by
  have := sigma_pos
  have : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  unfold height; positivity

lemma third_bounds (L : ℕ) : (((L : ℤ) / 3 : ℤ) : ℝ) ≤ L / 3 ∧
    (L : ℝ) / 3 < (((L : ℤ) / 3 : ℤ) : ℝ) + 1 := by
  have h₁ : 3 * ((L : ℤ) / 3) ≤ L := by omega
  have h₂ : (L : ℤ) < 3 * ((L : ℤ) / 3) + 3 := by omega
  have h₃ : (3 : ℝ) * (((L : ℤ) / 3 : ℤ) : ℝ) ≤ L := by exact_mod_cast h₁
  have h₄ : (L : ℝ) < 3 * (((L : ℤ) / 3 : ℤ) : ℝ) + 3 := by exact_mod_cast h₂
  constructor <;> linarith

/-- Off the events the interpolated passage has the modulus r at distance ρ. -/
lemma field_good {w : Weights} {h : ℝ} {m b Q : ℕ} {R V D B ρ r : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (hV : (Q : ℝ) * b + 1 ≤ V) (hL : 6 * V ≤ levels h m)
    (H₁ : ∀ q ∈ Icc (-(Q : ℤ)) Q,
      ¬ BadEnds V D (levels h m) b ((levels h m : ℤ) / 3 + q * b) w)
    (H₂ : ∀ q ∈ Icc (-(Q : ℤ)) Q, ¬ BadStarts V D (levels h m) b (q * b) w)
    (hQ : R * unit m + 2 ≤ Q * b) (hρ : ρ * unit m + 2 ≤ b) (hr : 4 * D ≤ r * height m)
    (h₀ : |centred w 0 0 (levels h m) ((levels h m : ℤ) / 3)| ≤ B * height m) :
    |cellField h m w 0 0| ≤ B + r ∧ ∀ x x' y y', |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R →
      |x - x'| ≤ ρ → |y - y'| ≤ ρ → |cellField h m w x y - cellField h m w x' y'| ≤ r := by
  have hu := unit_pos m
  have hh := height_pos m
  obtain ⟨c₁, c₂⟩ := third_bounds (levels h m)
  set L := levels h m with hLdef
  set c : ℤ := (L : ℤ) / 3 with hc
  have b₀ : (0 : ℤ) < b := by exact_mod_cast hb
  have real {i : ℤ} (h : |i| ≤ Q * b) : |(i : ℝ)| ≤ V - 1 := by
    have : |(i : ℝ)| ≤ Q * b := by exact_mod_cast h
    linarith
  have reach {i j : ℤ} (hi : |i| ≤ Q * b) (hj : |j - c| ≤ Q * b) : Reach i L j := by
    have k₁ := abs_le.1 (real hi)
    have k₂ := abs_le.1 (real hj)
    push_cast at k₂
    constructor
    · have : (i : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have : (j : ℝ) ≤ i + L := by linarith
      exact_mod_cast this
  have mid {q : ℤ} (hq : q ∈ Icc (-(Q : ℤ)) Q) : |(q * b : ℤ)| ≤ Q * b := by
    rw [abs_mul, abs_of_pos b₀]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hq.1, hq.2⟩) b₀.le
  have K₁ : ∀ q ∈ Icc (-(Q : ℤ)) Q, ∀ i j j' : ℤ, |i| ≤ Q * b → |j - c| ≤ Q * b →
      |j' - c| ≤ Q * b → j ∈ Icc (c + q * b) (c + q * b + b) →
      j' ∈ Icc (c + q * b) (c + q * b + b) →
      |centred w i 0 L j - centred w i 0 L j'| ≤ D := by
    intro q hq i j j' hi hj hj' m₁ m₂
    by_contra hn
    refine H₁ q hq ⟨i, j, j', reach hi hj, reach hi hj', ?_, ?_, m₁, m₂, not_le.1 hn⟩
    · simpa using (real hi).trans (by linarith)
    · have k := abs_le.1 (real (mid hq))
      push_cast at k ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have K₂ : ∀ q ∈ Icc (-(Q : ℤ)) Q, ∀ i i' j : ℤ, |i| ≤ Q * b → |i'| ≤ Q * b →
      |j - c| ≤ Q * b → i ∈ Icc (q * b : ℤ) (q * b + b) → i' ∈ Icc (q * b : ℤ) (q * b + b) →
      |centred w i 0 L j - centred w i' 0 L j| ≤ D := by
    intro q hq i i' j hi hi' hj m₁ m₂
    by_contra hn
    refine H₂ q hq ⟨i, i', j, reach hi hj, reach hi' hj, ?_, ?_, m₁, m₂, not_le.1 hn⟩
    · have k := (real (mid hq)).trans (by linarith : V - 1 ≤ V)
      simpa using k
    · have k := abs_le.1 (real hj)
      push_cast at k ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have K : ∀ i i' j j' : ℤ, |i| ≤ Q * b → |i'| ≤ Q * b → |j - c| ≤ Q * b → |j' - c| ≤ Q * b →
      |i - i'| ≤ b → |j - j'| ≤ b →
      |scaled (scale m) w L i j - scaled (scale m) w L i' j'| ≤ r := by
    intro i i' j j' hi hi' hj hj' di dj
    have k := lattice_osc (G := fun i j => centred w i 0 L j) b₀ K₁ K₂ hi hi' hj hj' di dj
    change |centred w i 0 L j / height m - centred w i' 0 L j' / height m| ≤ r
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact k.trans hr
  have QZ : ((Q : ℤ) : ℝ) = Q := by push_cast; rfl
  have bZ : ((b : ℤ) : ℝ) = b := by push_cast; rfl
  constructor
  · have k : |cellField h m w 0 0 - scaled (scale m) w L 0 c| ≤ r := by
      refine twoLinear_near fun i j hi hj => ?_
      have h₁ := hi.bounds
      have h₂ := hj.bounds
      rw [← hLdef] at h₂
      simp only [zero_mul, zero_add, zero_sub] at h₁ h₂
      have i₁ : -1 < i := by exact_mod_cast h₁.1
      have i₂ : i ≤ 1 := by exact_mod_cast h₁.2
      have j₁ : c - 1 < j := by
        have : ((c - 1 : ℤ) : ℝ) < j := by push_cast; linarith
        exact_mod_cast this
      have j₂ : j < c + 2 := by
        have : (j : ℝ) < ((c + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have Qb : (1 : ℤ) ≤ Q * b := by
        have : (1 : ℝ) ≤ Q * b := by nlinarith
        exact_mod_cast this
      have a₁ : |i| ≤ 1 := abs_le.2 ⟨by omega, i₂⟩
      have a₂ : |j - c| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
      exact K i 0 j c (a₁.trans Qb) (by simp; positivity) (a₂.trans Qb) (by simp; positivity)
        (by simpa using a₁.trans b₀) (a₂.trans b₀)
    have k' : |scaled (scale m) w L 0 c| ≤ B := by
      change |centred w 0 0 L c / height m| ≤ B
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      exact h₀
    have := abs_sub_abs_le_abs_sub (cellField h m w 0 0) (scaled (scale m) w L 0 c)
    linarith
  · intro x x' y y' hx hx' hy hy' dx dy
    have mul {x X : ℝ} (hx : |x| ≤ X) : |x * unit m| ≤ X * unit m := by
      rw [abs_mul, abs_of_pos hu]
      exact mul_le_mul_of_nonneg_right hx hu.le
    have mid {y : ℝ} (hy : |y| ≤ R) : |y * unit m + L / 3 - c| ≤ R * unit m + 1 := by
      have := abs_le.1 (mul hy)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine field_osc (c := c) (b := b) (Q := Q) (S := R * unit m + 1) K ?_ ?_ ?_ (mid hy)
      (mid hy') ?_ ?_
    · rw [QZ, bZ]; linarith
    · linarith [mul hx]
    · linarith [mul hx']
    · rw [bZ, ← sub_mul]; linarith [mul dx]
    · rw [bZ, add_sub_add_right_eq_sub, ← sub_mul]; linarith [mul dy]

/-! ### The choice of the level -/

lemma choose_level (K₁ K₂ R : ℝ) {κ r ε : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ u : ℝ, 1 ≤ u ∧ K₁ * u⁻¹ ≤ r ∧ (u ^ 4)⁻¹ ≤ κ ∧
      K₂ * (R * u ^ 4 + 4) * Real.exp (-u) ≤ ε := by
  have e₁ : Tendsto (fun u : ℝ => K₁ * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul K₁
  have e₂ : Tendsto (fun u : ℝ => (u ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have e₃ : Tendsto (fun u : ℝ => K₂ * (R * u ^ 4 + 4) * Real.exp (-u)) atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (K₂ * R)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (4 * K₂))
    simp only [mul_zero, add_zero] at this
    exact this.congr fun u => by ring
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((e₁.eventually_le_const hr).and ((e₂.eventually_le_const hκ).and
      (e₃.eventually_le_const hε)))).exists
  exact ⟨u, h₁, h₂, h₃, h₄⟩

lemma cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma square {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma scale_tendsto : Tendsto (fun m => (scale m : ℝ)) atTop atTop := by
  unfold scale
  push_cast
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)

lemma root_tendsto : Tendsto (fun m => (scale m : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp scale_tendsto

/-- The sizes in cube roots: a of the scale and l of the number of levels. -/
lemma level_bounds {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) : ∀ᶠ m in atTop, 1 ≤ levels h m ∧
    (h / 2) ^ (1 / 3 : ℝ) * (scale m : ℝ) ^ (1 / 3 : ℝ) ≤ (levels h m : ℝ) ^ (1 / 3 : ℝ) ∧
    (levels h m : ℝ) ^ (1 / 3 : ℝ) ≤ (scale m : ℝ) ^ (1 / 3 : ℝ) := by
  filter_upwards [scale_tendsto.eventually_ge_atTop (2 / h)] with m hm
  have s₀ : (0 : ℝ) ≤ scale m := by positivity
  have h₂ : 2 ≤ h * scale m := by rwa [div_le_iff₀' h₀] at hm
  have low : h * scale m < levels h m + 1 := Nat.lt_floor_add_one _
  have up : (levels h m : ℝ) ≤ h * scale m := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < levels h m := by linarith
    exact_mod_cast this
  · rw [← Real.mul_rpow (by positivity) s₀]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  · refine Real.rpow_le_rpow (by positivity) (up.trans ?_) (by norm_num)
    exact mul_le_of_le_one_left s₀ h₁

/-! ### The probability of the bad events -/

/-- The bound A and the modulus r at distance ρ, on the square of radius R. -/
def Tame (h R A ρ r : ℝ) (m : ℕ) (w : Weights) : Prop :=
  (∀ x y, |x| ≤ R → |y| ≤ R → |cellField h m w x y| ≤ A) ∧
    ∀ x x' y y', |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R → |x - x'| ≤ ρ → |y - y'| ≤ ρ →
      |cellField h m w x y - cellField h m w x' y'| ≤ r

/-- The strip at the centre bounds the centred passage. -/
lemma centre_bound {w : Weights} {c C u : ℝ} {L : ℕ} (c₀ : 0 < c) (C₀ : 0 < C) (L₁ : 1 ≤ L)
    (h : InStrip c C u w 0 0 L ((L : ℤ) / 3)) :
    |centred w 0 0 L ((L : ℤ) / 3)| ≤ (C + C * u) * (L : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨c₁, c₂⟩ := third_bounds L
  have d : (1 : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast L₁) (by norm_num)
  have d₀ : (0 : ℝ) < (L : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have o : offset 0 L ((L : ℤ) / 3) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, offset, abs_div, abs_of_pos d₀, div_le_one d₀, Int.cast_zero]
    exact (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ (1 : ℝ)).trans d
  obtain ⟨k₁, k₂⟩ := h
  set o' := offset 0 L ((L : ℤ) / 3) ^ 2
  have o₀ : 0 ≤ o' := sq_nonneg _
  have l₀ : (0 : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by positivity
  refine abs_le.2 ⟨le_trans ?_ k₁, k₂.trans ?_⟩
  · rw [← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ l₀
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ l₀
    nlinarith [mul_nonneg c₀.le o₀]

/-- The union bound over the blocks. -/
lemma block_union {T : Type} [MeasurableSpace T] {μ : Measure T} {E₀ : Set T} {E : ℤ → Set T}
    {p q : ℝ} (Q : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h₀ : μ E₀ ≤ ENNReal.ofReal p)
    (h : ∀ a, μ (E a) ≤ ENNReal.ofReal q) :
    μ (E₀ ∪ ⋃ a ∈ Finset.Icc (-(Q : ℤ)) Q, E a) ≤ ENNReal.ofReal (p + (2 * Q + 1) * q) := by
  have card : ((Finset.Icc (-(Q : ℤ)) Q).card : ℝ) = 2 * Q + 1 := by
    have : (Finset.Icc (-(Q : ℤ)) Q).card = 2 * Q + 1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast; ring
  calc _ ≤ μ E₀ + ∑ a ∈ Finset.Icc (-(Q : ℤ)) Q, μ (E a) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal p + ∑ _a ∈ Finset.Icc (-(Q : ℤ)) Q, ENNReal.ofReal q :=
      add_le_add h₀ (Finset.sum_le_sum fun a _ => h a)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, card,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp (by positivity)]

theorem tame_likely (hP : PointTail) (hM : LatticeModulus) {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1)
    {R r ε : ℝ} (hR : 1 ≤ R) (hr : 0 < r) (hε : 0 < ε) : ∃ A ρ : ℝ, 0 < ρ ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ᶠ m in atTop, μ {τ | ¬ Tame h R A ρ r m (w τ)} ≤ ENNReal.ofReal ε := by
  obtain ⟨cp, Cp, cp₀, Cp₀, hP⟩ := hP
  have l₀ := ell_pos
  have s₀ := sigma_pos
  set κ : ℝ := (h / 2) ^ (1 / 3 : ℝ) with hκ
  have κ₀ : 0 < κ := by rw [hκ]; positivity
  set J : ℝ := max 1 ((2 * R + 7) * ell / κ ^ 2) with hJ
  obtain ⟨C, C₀, hM⟩ := hM J (le_max_left _ _)
  obtain ⟨u, u₁, uD, uδ, uε⟩ := choose_level (4 * C * √(2 * ell) / sigma) (Cp + 4 * C) R
    (κ := min 1 (κ ^ 2 / (2 * ell))) (by positivity) hr hε
  have u₀ : 0 < u := by linarith
  set δ : ℝ := (u ^ 4)⁻¹ with hδ
  have δ₀ : 0 < δ := by positivity
  have δ₁ : δ ≤ 1 := uδ.trans (min_le_left _ _)
  have δ₂ : 2 * ell * δ ≤ κ ^ 2 := by
    have := uδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set B : ℝ := (Cp + Cp * u) / sigma with hB
  set p : ℕ := ⌈2 * R / δ⌉₊ + 1 with hp
  have hpR : R ≤ p * (δ / 2) := by
    have : 2 * R / δ ≤ p := (Nat.le_ceil _).trans (by rw [hp]; push_cast; linarith)
    rw [div_le_iff₀ δ₀] at this
    linarith
  refine ⟨B + r + p * r, δ / 2, by positivity, fun T _ μ _ w hw => ?_⟩
  filter_upwards [level_bounds h₀ h₁,
    root_tendsto.eventually_ge_atTop (max 1 (max (4 / (δ * ell)) (6 * J / κ)))] with m hm ha
  obtain ⟨L₁, la, al⟩ := hm
  set L := levels h m with hL
  set a : ℝ := (scale m : ℝ) ^ (1 / 3 : ℝ) with haD
  set l : ℝ := (L : ℝ) ^ (1 / 3 : ℝ) with hlD
  have a₁ : 1 ≤ a := (le_max_left _ _).trans ha
  have a₂ : 4 ≤ δ * ell * a := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    rwa [div_le_iff₀' (by positivity)] at this
  have a₃ : 6 * J ≤ κ * a := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    rwa [div_le_iff₀' κ₀] at this
  have a₀ : 0 < a := by linarith
  have aa : a ≤ a ^ 2 := by nlinarith
  have ll : l ^ 2 = (L : ℝ) ^ (2 / 3 : ℝ) := square (by positivity)
  have lll : l ^ 3 = L := cube (by positivity)
  have um : unit m = ell * a ^ 2 := by rw [unit, haD, square (by positivity)]
  have l₁ : 0 < l := lt_of_lt_of_le (by positivity) la
  have la₂ : κ ^ 2 * a ^ 2 ≤ l ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) la 2
  have M₀ : 4 ≤ δ * unit m := by
    rw [um]
    calc 4 ≤ δ * ell * a := a₂
      _ ≤ δ * ell * a ^ 2 := mul_le_mul_of_nonneg_left aa (by positivity)
      _ = _ := by ring
  have M₁ : 4 ≤ unit m := M₀.trans (mul_le_of_le_one_left (unit_pos m).le δ₁)
  set b : ℕ := ⌈δ * unit m⌉₊ with hb
  set Q : ℕ := ⌈R / δ⌉₊ + 2 with hQ
  have b₁ : δ * unit m ≤ b := Nat.le_ceil _
  have b₂ : (b : ℝ) ≤ 2 * (δ * unit m) := by
    have : (b : ℝ) < δ * unit m + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have b₀ : 0 < b := Nat.ceil_pos.2 (by linarith)
  have Q₁ : R / δ + 2 ≤ Q := by rw [hQ]; push_cast; linarith [Nat.le_ceil (R / δ)]
  have Q₂ : (Q : ℝ) ≤ R / δ + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R / δ by positivity)
    rw [hQ]; push_cast; linarith
  have rδ : R / δ * δ = R := div_mul_cancel₀ _ δ₀.ne'
  have blow : R * unit m + 2 ≤ Q * b := by
    calc R * unit m + 2 ≤ (R / δ + 2) * (δ * unit m) := by
          rw [show (R / δ + 2) * (δ * unit m) = R / δ * δ * unit m + 2 * (δ * unit m) by ring, rδ]
          linarith
      _ ≤ Q * b := mul_le_mul Q₁ b₁ (by linarith) (by positivity)
  have bup : (Q : ℝ) * b + 1 ≤ J * l ^ 2 := by
    calc (Q : ℝ) * b + 1 ≤ (R / δ + 3) * (2 * (δ * unit m)) + 1 := by
          linarith [mul_le_mul Q₂ b₂ (by positivity) (by positivity)]
      _ = 2 * (R / δ * δ) * unit m + 6 * (δ * unit m) + 1 := by ring
      _ ≤ (2 * R + 7) * unit m := by
          rw [rδ]
          linarith [mul_le_of_le_one_left (unit_pos m).le δ₁]
      _ = (2 * R + 7) * ell / κ ^ 2 * (κ ^ 2 * a ^ 2) := by rw [um]; field_simp
      _ ≤ J * l ^ 2 := mul_le_mul (le_max_right _ _) la₂ (by positivity) (by positivity)
  have bl : (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← ll]
    calc (b : ℝ) ≤ 2 * ell * δ * a ^ 2 := by rw [um] at b₂; linarith
      _ ≤ κ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right δ₂ (by positivity)
      _ ≤ _ := la₂
  have hV : 6 * (J * l ^ 2) ≤ L := by
    rw [← lll]
    calc 6 * (J * l ^ 2) = 6 * J * l ^ 2 := by ring
      _ ≤ l * l ^ 2 := mul_le_mul_of_nonneg_right (a₃.trans la) (by positivity)
      _ = _ := by ring
  set D : ℝ := C * u * √b with hD
  have hh : height m = sigma * a := rfl
  have hDr : 4 * D ≤ r * height m := by
    have sb : √b ≤ √(2 * ell) * (u⁻¹ ^ 2 * a) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [um] at b₂
      calc (b : ℝ) ≤ _ := b₂
        _ = _ := by rw [hδ]; field_simp
    calc 4 * D ≤ 4 * (C * u * (√(2 * ell) * (u⁻¹ ^ 2 * a))) := by rw [hD]; gcongr
      _ = 4 * C * √(2 * ell) / sigma * u⁻¹ * (sigma * a) := by field_simp
      _ ≤ r * height m := by rw [hh]; exact mul_le_mul_of_nonneg_right uD (by positivity)
  let c : ℤ := (L : ℤ) / 3
  let I : Finset ℤ := Finset.Icc (-(Q : ℤ)) Q
  let E₀ : Set T := {τ | ¬ InStrip cp Cp u (w τ) 0 0 L c}
  let E₁ (q : ℤ) : Set T := {τ | BadEnds (J * (L : ℝ) ^ (2 / 3 : ℝ)) D L b (c + q * b) (w τ)}
  let E₂ (q : ℤ) : Set T := {τ | BadStarts (J * (L : ℝ) ^ (2 / 3 : ℝ)) D L b (q * b) (w τ)}
  have sub : {τ | ¬ Tame h R (B + r + p * r) (δ / 2) r m (w τ)} ⊆
      E₀ ∪ ⋃ q ∈ I, (E₁ q ∪ E₂ q) := by
    intro τ hτ
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    obtain ⟨n₀, n₁⟩ := hn
    refine hτ ?_
    have strip : InStrip cp Cp u (w τ) 0 0 L c := not_not.1 n₀
    have cen : |centred (w τ) 0 0 L c| ≤ B * height m := by
      refine (centre_bound cp₀ Cp₀ L₁ strip).trans ?_
      rw [show B * height m = (Cp + Cp * u) * a by rw [hB, hh]; field_simp]
      exact mul_le_mul_of_nonneg_left al (by positivity)
    obtain ⟨z₀, z₁⟩ := field_good (w := w τ) (h := h) (m := m) (b := b) (Q := Q) (R := R)
      (V := J * (L : ℝ) ^ (2 / 3 : ℝ)) (D := D) (B := B) (ρ := δ / 2) (r := r) b₀ (by linarith)
      (by rw [← ll]; exact bup) (by rw [← ll]; exact hV)
      (fun q hq h => (n₁ q (Finset.mem_Icc.2 hq)).1 h)
      (fun q hq h => (n₁ q (Finset.mem_Icc.2 hq)).2 h) blow (by linarith) hDr cen
    exact ⟨fun x y hx hy => bound_of_osc p (by omega) hpR z₀ z₁ hx hy, z₁⟩
  have m₀ : μ E₀ ≤ ENNReal.ofReal (Cp * Real.exp (-u)) := by
    refine hP T μ w hw 0 0 c L u L₁ ⟨?_, ?_⟩ u₁
    · change (0 : ℤ) ≤ (L : ℤ) / 3; omega
    · change (L : ℤ) / 3 ≤ 0 + L; omega
  have m₁ (q : ℤ) : μ (E₁ q ∪ E₂ q) ≤ ENNReal.ofReal (2 * (C * Real.exp (-u))) := by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hM T μ w hw 0 0 (c + q * b) L b u L₁ b₀ bl u₁).1
      (hM T μ w hw 0 0 (q * b) L b u L₁ b₀ bl u₁).2
  refine (measure_mono sub).trans ((block_union Q (by positivity) (by positivity) m₀ m₁).trans ?_)
  rw [show Cp * Real.exp (-u) + (2 * Q + 1) * (2 * (C * Real.exp (-u))) =
    (Cp + (2 * Q + 1) * (2 * C)) * Real.exp (-u) by ring]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ uε)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have e : R / δ = R * u ^ 4 := by rw [hδ, div_inv_eq_mul]
  rw [e] at Q₂
  have : 0 ≤ R * u ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left Q₂ C₀.le, mul_nonneg Cp₀.le this]

/-! ### Measurability and tightness -/

lemma passage_measurable (i l : ℤ) (L : ℕ) (j : ℤ) :
    Measurable fun w : Weights => passage w i l L j := by
  induction L generalizing j with
  | zero => exact measurable_const
  | succ L ih =>
    unfold passage
    split_ifs
    · exact (ih j).add (measurable_pi_apply _)
    · exact (ih (j - 1)).add (measurable_pi_apply _)
    · exact ((ih j).max (ih (j - 1))).add (measurable_pi_apply _)

lemma scaled_measurable (n L : ℕ) (i j : ℤ) : Measurable fun w : Weights => scaled n w L i j := by
  have : Measurable fun w : Weights => (passage w i 0 L j : ℝ) :=
    measurable_from_nat.comp (passage_measurable i 0 L j)
  unfold scaled centred
  exact (this.sub_const _).div_const _

lemma cellField_measurable (h : ℝ) (m : ℕ) (x y : ℝ) :
    Measurable fun w : Weights => cellField h m w x y := by
  have k (i j : ℤ) := scaled_measurable (scale m) (levels h m) i j
  unfold cellField twoLinear oneLinear
  exact (((k _ _).const_mul _).add ((k _ _).const_mul _)).const_mul _ |>.add
    ((((k _ _).const_mul _).add ((k _ _).const_mul _)).const_mul _)

/-- The interpolated passage on a square. -/
def boxCell (h R : ℝ) (m : ℕ) (w : Weights) : C(Square R, ℝ) :=
  ⟨fun z => cellField h m w z.1 z.2, (cellField_continuous h m w).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩

lemma boxCell_measurable (h R : ℝ) (m : ℕ) : Measurable (boxCell h R m) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => cellField_measurable h m _ _

theorem boxCell_tight (hP : PointTail) (hM : LatticeModulus) {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) :
    IsTightMeasureSet (range fun m => μ.map fun τ => boxCell h R m (w τ)) := by
  have meas (m : ℕ) : Measurable fun τ => boxCell h R m (w τ) :=
    (boxCell_measurable h R m).comp hw.measurable
  have (m : ℕ) : IsProbabilityMeasure (μ.map fun τ => boxCell h R m (w τ)) :=
    (Measure.isProbabilityMeasure_map_iff (meas m).aemeasurable).2 inferInstance
  refine tight_of_eventually fun ε hε r hr => ?_
  obtain ⟨e, -, e₀, e₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have e₀' : 0 < e := ENNReal.ofReal_pos.1 e₀
  obtain ⟨A, ρ, hρ, H⟩ := tame_likely hP hM h₀ h₁ hR (show 0 < r / 3 by positivity) e₀'
  obtain ⟨F, hF, sub⟩ := net_of_modulus (K := Square R) (A := A) hρ (show 0 < r / 3 by positivity)
  refine ⟨F, hF, ?_⟩
  filter_upwards [H T μ w hw] with m hm
  have mF : MeasurableSet (⋃ f ∈ F, Metric.closedBall f r) :=
    (hF.isClosed_biUnion fun f _ => Metric.isClosed_closedBall).measurableSet
  rw [Measure.map_apply (meas m) mF.compl]
  refine (measure_mono fun τ hτ => ?_).trans (hm.trans e₁.le)
  intro ht
  refine hτ ?_
  have k := sub (a := boxCell h R m (w τ)) ⟨fun z => ht.1 _ _ (abs_le.2 z.1.2) (abs_le.2 z.2.2),
    fun z z' d => ?_⟩
  · rwa [mul_div_cancel₀ r (by norm_num : (3 : ℝ) ≠ 0)] at k
  · rw [Prod.dist_eq, max_le_iff] at d
    exact ht.2 _ _ _ _ (abs_le.2 z.1.2) (abs_le.2 z'.1.2) (abs_le.2 z.2.2) (abs_le.2 z'.2.2)
      d.1 d.2

end Geo
end TetrominoDeposition.Goe
