/-
Le Chen. T:goe-flat by the short route: with large probability no maximal path
between two cells meets a wall far from both.
-/
module

public import TetrominoDeposition.Goe.GeoWall

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The passages along a wall -/

lemma wall_offset (β n : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    offset (wall β n) L (wall β (n + L)) ^ 2 ≤ 1 := by
  have d : (1 : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  have d₀ : (0 : ℝ) < (L : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have h₁ : 3 * (wall β (n + L) - wall β n) ≤ (L : ℤ) + 2 := by unfold wall; omega
  have h₂ : (L : ℤ) - 2 ≤ 3 * (wall β (n + L) - wall β n) := by unfold wall; omega
  have h₁ : 3 * ((wall β (n + L) : ℝ) - wall β n) ≤ (L : ℝ) + 2 := by exact_mod_cast h₁
  have h₂ : (L : ℝ) - 2 ≤ 3 * ((wall β (n + L) : ℝ) - wall β n) := by exact_mod_cast h₂
  rw [sq_le_one_iff_abs_le_one, offset, abs_div, abs_of_pos d₀, div_le_one d₀]
  exact (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ (1 : ℝ)).trans d

lemma root_double (a : ℕ) :
    5 / 4 * ((2 ^ a : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 ^ (a + 1) : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
  have e : ((2 ^ (a + 1) : ℕ) : ℝ) = 2 * ((2 ^ a : ℕ) : ℝ) := by push_cast; ring
  have t : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [cube (by norm_num)]; norm_num
  rw [e, Real.mul_rpow (by norm_num) (by positivity)]
  gcongr

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights}

omit [IsProbabilityMeasure μ] in
lemma wall_likely (hC : PassageComposition) {c C : ℝ} (C₀ : 0 < C)
    (hP : ∀ (i l j : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → Reach i L j → 1 ≤ u →
      μ {τ | ¬ InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)))
    (β s : ℤ) (A : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    μ {τ | ¬ ∀ m l, m + l = 2 ^ A →
      -(64 * C * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along (w τ) β s 0 m ∧
      -(64 * C * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along (w τ) β s m l} ≤
        ENNReal.ofReal (4 * C * Real.exp (-u)) := by
  let q (a : ℕ) : ℝ := ((2 ^ a : ℕ) : ℝ) ^ (1 / 3 : ℝ)
  have q₀ (a : ℕ) : 0 < q a := by positivity
  let x (a : ℕ) : ℝ := (A : ℝ) - a
  let bad (n k : ℕ) : Set T := {τ | ¬ InStrip c C (u + n) (w τ)
    (wall β (s + (k * 2 ^ (A - n) : ℕ))) (s + (k * 2 ^ (A - n) : ℕ)) (2 ^ (A - n))
    (wall β (s + (k * 2 ^ (A - n) : ℕ) + (2 ^ (A - n) : ℕ)))}
  have sub : {τ | ¬ ∀ m l, m + l = 2 ^ A → -(64 * C * u * q A) ≤ along (w τ) β s 0 m ∧
      -(64 * C * u * q A) ≤ along (w τ) β s m l} ⊆
        ⋃ n ∈ Finset.range (A + 1), ⋃ k ∈ Finset.range (2 ^ n), bad n k := by
    intro τ hτ
    by_contra hn
    simp only [mem_iUnion, not_exists, Finset.mem_range] at hn
    refine hτ fun m l hml => ?_
    have key := chain (f := along (w τ) β s) (A := A)
      (g := fun a => if a ≤ A then C * (1 + u + x a) * q a else 0)
      (G := fun a => C * (8 * (5 + u + x a) + 16) * q a)
      (along_zero _ _ _) (along_add hC _ _ _) ?_ ?_ ?_ ?_ A 0 le_rfl (by simp) m l hml
    · simp only [zero_mul, zero_add, x, sub_self, add_zero] at key
      have : C * (8 * (5 + u) + 16) * q A ≤ 64 * C * u * q A := by
        refine mul_le_mul_of_nonneg_right ?_ (q₀ A).le
        nlinarith
      exact ⟨by linarith [key.1], by linarith [key.2]⟩
    · intro a k ha hk
      have h := not_not.1 (hn (A - a) (by omega) k hk)
      rw [Nat.sub_sub_self ha] at h
      have o := wall_offset β (s + (k * 2 ^ a : ℕ)) (L := 2 ^ a) Nat.one_le_two_pow
      simp only [ha, ite_true]
      refine le_trans ?_ h.1
      rw [← neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (q₀ a).le
      rw [Nat.cast_sub ha]
      simp only [x]
      nlinarith
    · intro a
      split_ifs with ha
      · have : (0 : ℝ) ≤ x a := sub_nonneg.2 (by exact_mod_cast ha)
        have := q₀ a
        positivity
      · exact le_rfl
    · simp only [Nat.zero_le, ite_true]
      have : (0 : ℝ) ≤ x 0 := by simp [x]
      refine mul_le_mul_of_nonneg_right ?_ (q₀ 0).le
      nlinarith
    · intro a ha
      simp only [ha.le, ite_true]
      have hx : x (a + 1) = x a - 1 := by simp only [x]; push_cast; ring
      have x₁ : 1 ≤ x a := by
        have : (a : ℝ) + 1 ≤ A := by exact_mod_cast ha
        simp only [x]; linarith
      have r := root_double a
      change 5 / 4 * q a ≤ q (a + 1) at r
      rw [hx]
      have := mul_le_mul_of_nonneg_left r
        (show 0 ≤ C * (8 * (5 + u + (x a - 1)) + 16) by
          have : 0 ≤ 5 + u + (x a - 1) := by linarith
          positivity)
      refine le_trans ?_ this
      have : 0 ≤ C * q a * (u + x a + 3) := by
        have := q₀ a
        have : 0 ≤ u + x a + 3 := by linarith
        positivity
      nlinarith
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have each (n : ℕ) : μ (⋃ k ∈ Finset.range (2 ^ n), bad n k) ≤
      ENNReal.ofReal (C * Real.exp (-u) * (3 / 4) ^ n) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hP _ _ _ _ _ Nat.one_le_two_pow (wall_reach _ _ _)
      (by linarith [n.cast_nonneg (α := ℝ)] : 1 ≤ u + n)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-(u + n)) = Real.exp (-u) * Real.exp (-1) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    have e₁ : 2 * Real.exp (-1) ≤ 3 / 4 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
      linarith
    have := pow_le_pow_left₀ (by positivity) e₁ n
    rw [mul_pow] at this
    rw [e]
    push_cast
    calc (2 : ℝ) ^ n * (C * (Real.exp (-u) * Real.exp (-1) ^ n)) =
        C * Real.exp (-u) * (2 ^ n * Real.exp (-1) ^ n) := by ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun n _ => each n).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have geo : ∑ n ∈ Finset.range (A + 1), (3 / 4 : ℝ) ^ n ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (3 / 4) ^ (A + 1) := by positivity
    rw [show ((3 / 4 : ℝ) ^ (A + 1) - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4) ^ (A + 1) by ring]
    linarith
  nlinarith [mul_pos C₀ (Real.exp_pos (-u))]

/-! ### No maximal path meets a far wall -/

/-- No maximal path between the labels in [p, q], with offset at most r, meets the wall. -/
def Missed (L : ℕ) (t β p q : ℤ) (r : ℝ) (w : Weights) : Prop :=
  ∀ i j : ℤ, i ∈ Icc p q → j - t ∈ Icc p q → Reach i L j → |offset i L j| ≤ r →
    ∀ l M : ℕ, l + M = L → Reach i l (wall β l) → Reach (wall β l) M j →
      centred w i 0 l (wall β l) + centred w (wall β l) l M j < centred w i 0 L j

lemma reach_trans {i r j : ℤ} {L M : ℕ} (h₁ : Reach i L r) (h₂ : Reach r M j) :
    Reach i (L + M) j := by
  unfold Reach at *; push_cast; omega

lemma missed_of (hC : PassageComposition) {c C K u r ρ : ℝ} (c₀ : 0 < c) (C₀ : 0 < C) (K₀ : 0 < K)
    (hu : 1 ≤ u) (hρ : 1 ≤ ρ) (num : (4 * K + 5 * C) * u + C * r ^ 2 < c / 16 * (ρ - 1) ^ 2)
    {L A E : ℕ} (hL : 1 ≤ L) (A₂ : 2 ^ A ≤ 8 * L) (hE : L + E = 2 ^ A) (LE : L ≤ E) {β : ℤ}
    {w : Weights} {i j : ℤ} (hr : |offset i L j| ≤ r)
    (far : ρ * (L : ℝ) ^ (2 / 3 : ℝ) ≤ |(i : ℝ) - β|)
    (al : ∀ m l, m + l = 2 ^ A →
      -(K * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along w β (-(L : ℤ)) 0 m ∧
      -(K * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along w β (-(L : ℤ)) m l)
    (s₁ : Reach i E (wall β E) → InStrip c C u w i 0 E (wall β E))
    (s₂ : Reach (wall β (-(L : ℤ))) (2 * L) j →
      InStrip c C u w (wall β (-(L : ℤ))) (-(L : ℤ)) (2 * L) j)
    (s₃ : InStrip c C u w i 0 L j) {l M : ℕ} (hl : l + M = L) (h₁ : Reach i l (wall β l))
    (h₂ : Reach (wall β l) M j) :
    centred w i 0 l (wall β l) + centred w (wall β l) l M j < centred w i 0 L j := by
  subst hl
  have lE : l ≤ E := by omega
  have r₁ : Reach i E (wall β E) := by
    have := reach_trans h₁ (wall_reach β l (E - l))
    rwa [show l + (E - l) = E by omega, show (l : ℤ) + ((E - l : ℕ) : ℤ) = E by omega] at this
  have r₂ : Reach (wall β (-((l + M : ℕ) : ℤ))) (2 * (l + M)) j := by
    have := reach_trans (wall_reach β (-((l + M : ℕ) : ℤ)) (2 * l + M))
      (by rwa [show -((l + M : ℕ) : ℤ) + ((2 * l + M : ℕ) : ℤ) = l by push_cast; ring] :
        Reach (wall β (-((l + M : ℕ) : ℤ) + ((2 * l + M : ℕ) : ℤ))) M j)
    rwa [show 2 * l + M + M = 2 * (l + M) by ring] at this
  have b := hit hC w h₁ h₂ lE
  have a := al (2 * l + M) (E - l) (by omega)
  have k₁ := (s₁ r₁).2
  have k₂ := (s₂ r₂).2
  have k₃ := s₃.1
  set L := l + M with hLd
  have L₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set Λ : ℝ := (L : ℝ) ^ (1 / 3 : ℝ) with hΛ
  have Λ₁ : 1 ≤ Λ := Real.one_le_rpow L₁ (by norm_num)
  have Λ₀ : 0 < Λ := by linarith
  have up {n : ℕ} (h : n ≤ 8 * L) : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * Λ := by
    have e : ((8 : ℝ) * L) ^ (1 / 3 : ℝ) = 2 * Λ := by
      have e₀ : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [Real.mul_rpow (by norm_num) (by positivity), e₀]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  have e₁ := up (n := E) (by omega)
  have e₂ := up (n := 2 * L) (by omega)
  have e₃ := up A₂
  set x₁ : ℝ := (E : ℝ) ^ (1 / 3 : ℝ) with hx₁
  have low : Λ ≤ x₁ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast LE) (by norm_num)
  have x₀ : 0 < x₁ := by linarith
  set o : ℝ := offset i E (wall β E) ^ 2 with ho
  have big : (ρ - 1) ^ 2 / 16 ≤ o := by
    rw [← square (by positivity), ← hΛ] at far
    have w₁ : (E : ℤ) - 2 ≤ 3 * (wall β E - β) := by unfold wall; omega
    have w₂ : 3 * (wall β E - β) ≤ (E : ℤ) := by unfold wall; omega
    have w₁ : (E : ℝ) - 2 ≤ 3 * ((wall β E : ℝ) - β) := by exact_mod_cast w₁
    have w₂ : 3 * ((wall β E : ℝ) - β) ≤ (E : ℝ) := by exact_mod_cast w₂
    have n₁ : (ρ - 1) * Λ ^ 2 ≤ |(wall β E : ℝ) - i - E / 3| := by
      have := abs_sub_abs_le_abs_sub ((i : ℝ) - β) ((wall β E : ℝ) - β - E / 3)
      have h₁ : |(wall β E : ℝ) - β - E / 3| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h₂ : |(i : ℝ) - β - ((wall β E : ℝ) - β - E / 3)| = |(wall β E : ℝ) - i - E / 3| := by
        rw [← abs_neg]; congr 1; ring
      nlinarith
    have n₂ : (ρ - 1) / 4 ≤ |offset i E (wall β E)| := by
      rw [offset, abs_div, ← square (by positivity), ← hx₁, abs_of_pos (by positivity : 0 < x₁ ^ 2),
        le_div_iff₀ (by positivity)]
      refine le_trans ?_ n₁
      have : x₁ ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ (ρ - 1) / 4)]
    have := pow_le_pow_left₀ (by linarith : 0 ≤ (ρ - 1) / 4) n₂ 2
    rw [sq_abs] at this
    linarith
  have Cu : 0 < C * u := by positivity
  have Ku : 0 < K * u := by positivity
  have f₁ : (-(c * o) + C * u) * x₁ ≤ -(c * ((ρ - 1) ^ 2 / 16)) * Λ + 2 * (C * u) * Λ := by
    have h₁ := mul_le_mul_of_nonneg_left big c₀.le
    have h₂ : 0 ≤ c * ((ρ - 1) ^ 2 / 16) := by positivity
    have h₃ := mul_le_mul_of_nonneg_left low h₂
    have h₄ := mul_le_mul_of_nonneg_right h₁ x₀.le
    have h₅ := mul_le_mul_of_nonneg_left e₁ Cu.le
    linarith
  have f₂ : (-(c * offset (wall β (-(L : ℤ))) (2 * L) j ^ 2) + C * u) *
      ((2 * L : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (C * u) * Λ := by
    have h₁ : 0 ≤ c * offset (wall β (-(L : ℤ))) (2 * L) j ^ 2 := by positivity
    have h₂ : 0 ≤ ((2 * L : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h₃ := mul_le_mul_of_nonneg_left e₂ Cu.le
    have h₄ := mul_nonneg h₁ h₂
    linarith
  have f₃ : -((C * r ^ 2 + C * u) * Λ) ≤ centred w i 0 L j := by
    refine le_trans ?_ k₃
    rw [← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ Λ₀.le
    have : offset i L j ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hr).1 (abs_le.1 hr).2
    have := mul_le_mul_of_nonneg_left this C₀.le
    linarith
  have f₄ := mul_le_mul_of_nonneg_left e₃ Ku.le
  have f₅ := mul_lt_mul_of_pos_right num Λ₀
  linarith [a.1, a.2]

/-- Cells of width about λ that cover the labels in [p, q]. -/
lemma cover {v : ℝ} (hv : 1 ≤ v) (p : ℤ) {i q : ℤ} (hi : i ∈ Icc p q) :
    ∃ k ∈ Finset.range (⌊2 * ((q - p : ℤ) : ℝ) / v⌋₊ + 1),
      (i : ℝ) ∈ Icc ((p + k * ⌊v⌋ : ℤ) : ℝ) ((p + k * ⌊v⌋ : ℤ) + v) := by
  have f₁ : 1 ≤ ⌊v⌋ := Int.le_floor.2 (by exact_mod_cast hv)
  have f₂ := Int.floor_le v
  have f₃ := Int.lt_floor_add_one v
  have f₄ : (1 : ℝ) ≤ ⌊v⌋ := by exact_mod_cast f₁
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi.1)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊v⌋)
  have a₀ : 0 < a := by omega
  have d₁ := Nat.div_mul_le_self n a
  have d₂ := Nat.lt_div_mul_add (a := n) a₀
  have d₁ : ((n / a : ℕ) : ℝ) * a ≤ n := by exact_mod_cast d₁
  have d₂ : (n : ℝ) < ((n / a : ℕ) : ℝ) * a + a := by exact_mod_cast d₂
  have en : (i : ℝ) = p + n := by
    have : i = p + n := by linarith
    rw [this]; push_cast; rfl
  rw [ha] at f₂ f₃ f₄ ⊢
  push_cast at f₂ f₃ f₄ ⊢
  refine ⟨n / a, ?_, ⟨by rw [en]; linarith, by rw [en]; linarith⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine Nat.le_floor ?_
  rw [le_div_iff₀ (by linarith)]
  have hq : (n : ℝ) ≤ (q : ℝ) - p := by
    have := hi.2
    have : (n : ℤ) ≤ q - p := by linarith
    exact_mod_cast this
  have : ((n / a : ℕ) : ℝ) * v ≤ ((n / a : ℕ) : ℝ) * (2 * a) := by
    gcongr
    linarith
  linarith

theorem wall_missed (hC : PassageComposition) (hP : PointTail) (hS : LatticeStrip) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (T : Type) [MeasurableSpace T] (μ : Measure T)
      [IsProbabilityMeasure μ] (w : T → Weights), FairWeights μ w →
      ∀ (L : ℕ) (t β p q : ℤ) (u r ρ : ℝ), 1 ≤ L → (L : ℤ) = 3 * t → 1 ≤ u → 1 ≤ ρ → p ≤ q →
        (∀ i ∈ Icc p q, ρ * (L : ℝ) ^ (2 / 3 : ℝ) ≤ |(i : ℝ) - β|) →
        K * (u + r ^ 2) < c * (ρ - 1) ^ 2 →
        μ {τ | ¬ Missed L t β p q r (w τ)} ≤
          ENNReal.ofReal (K * (1 + ((q : ℝ) - p) / (L : ℝ) ^ (2 / 3 : ℝ)) * Real.exp (-u)) := by
  obtain ⟨c₁, C₁, -, C₁₀, hP⟩ := hP
  obtain ⟨c, C, c₀, C₀, hS⟩ := hS
  refine ⟨c / 16, 256 * C₁ + 6 * C, by positivity, by positivity, ?_⟩
  intro T _ μ _ w hw L t β p q u r ρ hL ht hu hρ hpq far num
  have num' : (4 * (64 * C₁) + 5 * C) * u + C * r ^ 2 < c / 16 * (ρ - 1) ^ 2 := by
    have : 0 ≤ C₁ * r ^ 2 := by positivity
    have : 0 ≤ C * r ^ 2 := by positivity
    have : 0 ≤ C * u := by positivity
    nlinarith
  set A := Nat.log 2 (8 * L) with hA
  have A₂ : 2 ^ A ≤ 8 * L := Nat.pow_log_le_self 2 (by omega)
  have A₁ : 4 * L ≤ 2 ^ A := by
    have := Nat.lt_pow_succ_log_self one_lt_two (8 * L)
    rw [← hA, pow_succ] at this
    omega
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le (show L ≤ 2 ^ A by omega)
  set v : ℝ := (L : ℝ) ^ (2 / 3 : ℝ) with hv
  have v₁ : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  have wide {n : ℕ} (h : L ≤ n) : v ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  set N := ⌊2 * ((q - p : ℤ) : ℝ) / v⌋₊ + 1 with hN
  let e (k : ℕ) : ℤ := p + k * ⌊v⌋
  let B₀ : Set T := {τ | ¬ ∀ m l, m + l = 2 ^ A →
      -(64 * C₁ * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along (w τ) β (-(L : ℤ)) 0 m ∧
      -(64 * C₁ * u * ((2 ^ A : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤ along (w τ) β (-(L : ℤ)) m l}
  let B₁ (k : ℕ) : Set T := {τ | ¬ ∀ i j : ℤ, Reach i E j →
    (i : ℝ) ∈ Icc (e k : ℝ) (e k + (E : ℝ) ^ (2 / 3 : ℝ)) → InStrip c C u (w τ) i 0 E j}
  let B₂ (k : ℕ) : Set T := {τ | ¬ ∀ i j : ℤ, Reach i (2 * L) j →
    (j : ℝ) ∈ Icc ((e k + t : ℤ) : ℝ) ((e k + t : ℤ) + ((2 * L : ℕ) : ℝ) ^ (2 / 3 : ℝ)) →
      InStrip c C u (w τ) i (-(L : ℤ)) (2 * L) j}
  let B₃ (k : ℕ) : Set T := {τ | ¬ ∀ i j : ℤ, Reach i L j →
    (i : ℝ) ∈ Icc (e k : ℝ) (e k + (L : ℝ) ^ (2 / 3 : ℝ)) → InStrip c C u (w τ) i 0 L j}
  have sub : {τ | ¬ Missed L t β p q r (w τ)} ⊆
      B₀ ∪ ⋃ k ∈ Finset.range N, (B₁ k ∪ B₂ k ∪ B₃ k) := by
    intro τ hτ
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    obtain ⟨n₀, n₁⟩ := hn
    refine hτ fun i j hi hj hr ho l M hl h₁ h₂ => ?_
    obtain ⟨k, hk, ik⟩ := cover v₁ p hi
    obtain ⟨k', hk', jk⟩ := cover v₁ p hj
    refine missed_of hC c₀ C₀ (by positivity : 0 < 64 * C₁) hu hρ num' hL A₂ hE.symm (by omega) ho
      (far i hi) (not_not.1 n₀) (fun g => ?_) (fun g => ?_) ?_ hl h₁ h₂
    · exact not_not.1 (n₁ k hk).1.1 _ _ g ⟨ik.1, ik.2.trans (by gcongr; exact wide (by omega))⟩
    · refine not_not.1 (n₁ k' hk').1.2 _ _ g ?_
      have := wide (show L ≤ 2 * L by omega)
      push_cast at jk ⊢
      push_cast at this
      simp only [e]
      push_cast
      exact ⟨by linarith [jk.1], by linarith [jk.2]⟩
    · exact not_not.1 (n₁ k hk).2 _ _ hr ik
  have b₀ := wall_likely (μ := μ) (w := w) hC C₁₀ (fun i l j L u h₁ h₂ h₃ =>
    hP T μ w hw i l j L u h₁ h₂ h₃) β (-(L : ℤ)) A hu
  have b (k : ℕ) : μ (B₁ k ∪ B₂ k ∪ B₃ k) ≤ ENNReal.ofReal (3 * C * Real.exp (-u)) := by
    refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (hS T μ w hw 0 (e k) E u (by omega) hu).2
      (hS T μ w hw (-(L : ℤ)) (e k + t) (2 * L) u (by omega) hu).1)
      (hS T μ w hw 0 (e k) L u hL hu).2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add b₀ ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k _ => b k))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have qp : (0 : ℝ) ≤ (q : ℝ) - p := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith
  set x : ℝ := ((q : ℝ) - p) / v with hx
  have x₀ : 0 ≤ x := by positivity
  have hN' : (N : ℝ) ≤ 2 * x + 1 := by
    rw [hN]
    push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 2 * ((q : ℝ) - p) / v)
    rw [mul_div_assoc] at this
    rw [mul_div_assoc]
    linarith
  have ex := Real.exp_pos (-u)
  calc 4 * C₁ * Real.exp (-u) + N * (3 * C * Real.exp (-u)) ≤
        4 * C₁ * Real.exp (-u) + (2 * x + 1) * (3 * C * Real.exp (-u)) := by gcongr
    _ = (4 * C₁ + 3 * C + 6 * C * x) * Real.exp (-u) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ ex.le
      have : 0 ≤ C₁ * x := by positivity
      nlinarith

end Geo
end TetrominoDeposition.Goe
