/-
Le Chen. Proof of L:mix-cost: the windows of all durations 2^i, all first
ages and all places are used at once. A window far from z, or short against T, has a larger
parameter, and the budget of E:mix-53 pays for it. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Box
public import TetrominoDeposition.Mix.Costs.Weights
import TetrominoDeposition.Mix.Ordinary.Shape
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Ordinary (scale_grows)

/-- A countable union, when all finite sums have one bound. -/
lemma int_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℤ → Set Ω} {g : ℤ → ℝ} {b : ℝ} (h : ∀ j, P.real (E j) ≤ g j)
    (hs : ∀ F : Finset ℤ, ∑ j ∈ F, g j ≤ b) : P.real (⋃ j, E j) ≤ b := by
  have hg (j : ℤ) : 0 ≤ g j := measureReal_nonneg.trans (h j)
  refine ENNReal.toReal_le_of_le_ofReal (by simpa using hs ∅) ((measure_iUnion_le E).trans ?_)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ j ∈ F, P (E j) ≤ ∑ j ∈ F, ENNReal.ofReal (g j) := Finset.sum_le_sum fun j _ =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hg j)).2 (h j)
    _ = ENNReal.ofReal (∑ j ∈ F, g j) := (ENNReal.ofReal_sum_of_nonneg fun j _ => hg j).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hs F)

/-- The dyadic duration below h, or 1. -/
lemma dyadic {h T : ℝ} (hT : 1 ≤ T) (hh : h ≤ T) :
    ∃ i : ℕ, (2:ℝ) ^ i ≤ T ∧ h ≤ 2 * 2 ^ i ∧ max 1 h ≤ 2 * 2 ^ i ∧
      ((2:ℝ) ^ i ≤ h ∨ (2:ℝ) ^ i = 1) := by
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near (le_max_left 1 h) one_lt_two
  rw [pow_succ, mul_comm] at h2
  refine ⟨i, h1.trans (max_le hT hh), (le_max_right _ _).trans h2.le, h2.le, ?_⟩
  rcases le_total h 1 with k | k
  · rw [max_eq_left k] at h1
    exact .inr (le_antisymm h1 (one_le_pow₀ one_le_two))
  · rw [max_eq_right k] at h1
    exact .inl h1

/-- The bin of a site. -/
lemma bin_of {R : ℝ} (hR : 0 < R) (a z : ℝ) :
    ∃ j : ℤ, |a - (z + j * R)| ≤ R ∧ |(j:ℝ)| * R ≤ |a - z| + R := by
  have h := abs_sub_round ((a - z) / R)
  set j := round ((a - z) / R)
  have h1 : |a - (z + j * R)| ≤ R := by
    have e : a - (z + j * R) = ((a - z) / R - j) * R := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hR]
    nlinarith
  refine ⟨j, h1, ?_⟩
  have e : (j:ℝ) * R = (a - z) - (a - (z + j * R)) := by ring
  rw [← abs_of_pos hR, ← abs_mul, e, abs_of_pos hR]
  exact (abs_sub _ _).trans (by linarith)

/-- The parameter of a window is at most five times the budget. -/
lemma weight_le {u T H g m R R' : ℝ} {j : ℤ} (hu : 1 ≤ u) (hT : 0 < T) (hH : 0 < H) (hg : 0 < g)
    (hgH : g ≤ 2 * H) (hm : 0 ≤ m) (hR : 0 < R) (hR' : 0 < R') (hj : |(j:ℝ)| * R ≤ m + R)
    (hRR : R' ≤ T / H * R) :
    level (u + 2 * Real.log (2 + T / H)) j ≤
      5 * (u + Real.log (2 + T / g) + Real.log (2 + m / R')) := by
  have a₁ : 0 < T / H := by positivity
  have a₂ : 0 ≤ m / R' := by positivity
  have a₃ : 0 < T / g := by positivity
  have h1 : Real.log (2 + T / H) ≤ Real.log 2 + Real.log (2 + T / g) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : T / H ≤ 2 * (T / g) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hH hg]
      nlinarith
    linarith
  have h2 : Real.log (2 + |(j:ℝ)|) ≤ Real.log (2 + m / R') + Real.log (2 + T / H) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have k1 : |(j:ℝ)| ≤ m / R + 1 := by
      rw [div_add_one hR.ne', le_div_iff₀ hR]
      exact hj
    have k2 : m / R ≤ m / R' * (T / H) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hR']
      calc m * R' ≤ m * (T / H * R) := by gcongr
        _ = _ := by ring
    nlinarith
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h4 : 0 ≤ Real.log (2 + T / g) := Real.log_nonneg (by linarith)
  have h5 : 0 ≤ Real.log (2 + m / R') := Real.log_nonneg (by linarith)
  unfold level
  linarith

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The bounds of the window of the duration 2^i, the first age e + k 2^i and the bin j. -/
def Good (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) (e T u z : ℝ) (i k : ℕ) (j : ℤ) (ω : S) : Prop :=
  let B := A (max (2 ^ i) t₀)
  let w := level (u + 2 * Real.log (2 + T / 2 ^ i)) j
  Box X (e + k * 2 ^ i) (2 ^ i) (B ^ 2) (z + j * B ^ 2) qs lam ε (C * w ^ p) (C * w ^ p * B) ω

variable {X} {A : ℝ → ℝ} {t₀ qs lam ε C : ℝ} {p : ℕ}

lemma tau_nn {T : ℝ} (hT : 0 ≤ T) (i : ℕ) : 0 ≤ Real.log (2 + T / 2 ^ i) :=
  Real.log_nonneg (by have : 0 ≤ T / 2 ^ i := by positivity
                      linarith)

/-- The width at T against the width of a shorter window. -/
lemma width_ratio (ht : 1 ≤ t₀) (hA : ScaleFrom X t₀ A)
    (hR : ∀ a b, t₀ ≤ a → a ≤ b → A b / A a ≤ Real.sqrt (b / a)) {T H : ℝ} (hH : 0 < H)
    (hHT : H ≤ T) : A (max T t₀) ^ 2 ≤ T / H * A (max H t₀) ^ 2 := by
  have hm : 0 < max H t₀ := lt_max_of_lt_left hH
  have hB := (hA _ (le_max_right H t₀)).1
  have h := hR (max H t₀) (max T t₀) (le_max_right _ _) (max_le_max_right _ hHT)
  rw [div_le_iff₀ (by linarith)] at h
  have h1 : max T t₀ / max H t₀ ≤ T / H := by
    rw [div_le_div_iff₀ hm hH]
    rcases le_total T t₀ with k | k
    · rw [max_eq_right k, max_eq_right (hHT.trans k)]
      nlinarith
    · rw [max_eq_left k]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h2 := (hA _ (le_max_right T t₀)).1
  calc A (max T t₀) ^ 2 ≤ (Real.sqrt (max T t₀ / max H t₀) * A (max H t₀)) ^ 2 := by gcongr
    _ = max T t₀ / max H t₀ * A (max H t₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := by gcongr

/-- The windows give all bounds of E:mix-53. -/
theorem costs_of_windows (ht : 1 ≤ t₀) (hA : ScaleFrom X t₀ A)
    (hR : ∀ a b, t₀ ≤ a → a ≤ b → A b / A a ≤ Real.sqrt (b / a)) (hC : 1 ≤ C) {C' : ℝ}
    (hC' : C * 5 ^ p ≤ C') {e T u z : ℝ} (hT : 1 ≤ T) (hu : 1 ≤ u) {ω : S}
    (hω : ∀ (i k : ℕ) (j : ℤ), (2:ℝ) ^ i ≤ T → k ≤ ⌊T / 2 ^ i⌋₊ →
      Good X A t₀ qs lam ε C p e T u z i k j ω) :
    ω ∈ costsHold X A t₀ qs lam ε C' p e T u z := by
  intro r f x y hr hrf hf h V E
  have h0 : 0 < h := sub_pos.2 hrf
  obtain ⟨i, hi, hi2, hi1, hi3⟩ := dyadic hT (h := h) (by simp only [h]; linarith)
  have hH : (0:ℝ) < 2 ^ i := by positivity
  set H : ℝ := 2 ^ i with hHdef
  have hB := (hA _ (le_max_right H t₀)).1
  set B := A (max H t₀) with hBdef
  -- the first age
  have q0 : 0 ≤ (r - e) / H := div_nonneg (by linarith) hH.le
  let k := ⌊(r - e) / H⌋₊
  have k1 : k ≤ ⌊T / H⌋₊ := Nat.floor_le_floor (by gcongr; linarith)
  have k2 : (k:ℝ) * H ≤ r - e := (le_div_iff₀ hH).1 (Nat.floor_le q0)
  have k3 : r - e < (k + 1) * H := (div_lt_iff₀ hH).1 (Nat.lt_floor_add_one _)
  -- the bin of the closer end
  have hm : 0 ≤ min |(x:ℝ) - z| |(y:ℝ) - z| := le_min (abs_nonneg _) (abs_nonneg _)
  obtain ⟨j, j1, j2⟩ : ∃ j : ℤ, (|(x:ℝ) - (z + j * B ^ 2)| ≤ B ^ 2 ∨
      |(y:ℝ) - (z + j * B ^ 2)| ≤ B ^ 2) ∧
        |(j:ℝ)| * B ^ 2 ≤ min |(x:ℝ) - z| |(y:ℝ) - z| + B ^ 2 := by
    rcases min_choice |(x:ℝ) - z| |(y:ℝ) - z| with c | c
    · obtain ⟨j, a, b⟩ := bin_of (R := B ^ 2) (by positivity) (x:ℝ) z
      exact ⟨j, .inl a, by rw [c]; exact b⟩
    · obtain ⟨j, a, b⟩ := bin_of (R := B ^ 2) (by positivity) (y:ℝ) z
      exact ⟨j, .inr a, by rw [c]; exact b⟩
  have hBT := (hA _ (le_max_right T t₀)).1
  have wV : level (u + 2 * Real.log (2 + T / H)) j ≤ 5 * V :=
    weight_le hu (by linarith) hH (lt_max_of_lt_left one_pos) hi1 hm (by positivity)
      (by positivity) j2 (width_ratio ht hA hR hH hi)
  have g := hω i k j hi k1
  unfold Good at g
  rw [← hHdef, ← hBdef] at g
  set w := level (u + 2 * Real.log (2 + T / H)) j with hw
  have w0 : 0 ≤ w := by
    have := level_ge (w := u + 2 * Real.log (2 + T / H)) j
    have := tau_nn (T := T) (by linarith) i
    linarith
  have V0 : 0 ≤ V := by linarith
  have c1 : C * w ^ p ≤ C' * V ^ p := by
    calc C * w ^ p ≤ C * (5 * V) ^ p := by gcongr
      _ = C * 5 ^ p * V ^ p := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have c2 : B ≤ A (max h t₀) := by
    refine scale_grows (by positivity) ?_ (hA _ (le_max_right _ _)) (hA _ (le_max_right _ _))
    rcases hi3 with a | a
    · exact max_le_max_right _ a
    · rw [a, max_eq_right ht]
      exact le_max_right _ _
  have c0 : 0 ≤ C * w ^ p := by positivity
  have c3 : C * w ^ p * B ≤ E := by
    calc C * w ^ p * B ≤ C' * V ^ p * A (max h t₀) :=
          mul_le_mul c1 c2 (by linarith) (c0.trans c1)
      _ = E := by simp only [E]; ring
  obtain ⟨g₁, g₂⟩ := g r f x y (by linarith) hrf (by nlinarith) hi2 hi3 j1
  exact ⟨costs_mono g₁ (by linarith), fun a b =>
    Bins.connects_mono (g₂ a (c1.trans b)) (by linarith)⟩

/-- The failures of all windows have the bound of E:mix-53. -/
theorem windows_prob : ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
    (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ), 1 ≤ t₀ → ScaleFrom X t₀ A →
      (∀ a b, t₀ ≤ a → a ≤ b → A b / A a ≤ Real.sqrt (b / a)) → 1 ≤ C →
      (∀ s H z w : ℝ, 1 ≤ w → 1 ≤ H → H ≤ s →
        X.law.real {ω | ¬ Box X s H (A (max H t₀) ^ 2) z qs lam ε (C * w ^ p)
          (C * w ^ p * A (max H t₀)) ω} ≤ C * Real.exp (-w)) →
      ∀ e T u z : ℝ, 1 ≤ T → T ≤ e → 1 ≤ u →
        X.law.real (costsHold X A t₀ qs lam ε (Z * C * 5 ^ p) p e T u z)ᶜ ≤
          Z * C * 5 ^ p * Real.exp (-u) := by
  obtain ⟨Z, hZ, sum⟩ := level_sum
  refine ⟨2 * Z, by linarith, fun S _ X A t₀ qs lam ε C p ht hA hR hC box e T u z hT hTe hu => ?_⟩
  have := X.prob
  have hT0 : 0 < T := by linarith
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near hT one_lt_two
  let bad (i k : ℕ) (j : ℤ) : Set S := {ω | ¬ Good X A t₀ qs lam ε C p e T u z i k j ω}
  let K (i : ℕ) := Finset.range (⌊T / 2 ^ i⌋₊ + 1)
  let D := Z * C * Real.exp (-u)
  have hD : 0 ≤ D := by positivity
  have b₁ (i k : ℕ) (hi : i ≤ n) : X.law.real (⋃ j, bad i k j) ≤ D / (2 + T / 2 ^ i) ^ 2 := by
    have hiT : (2:ℝ) ^ i ≤ T := (pow_le_pow_right₀ one_le_two hi).trans n1
    have h1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    have tn := tau_nn hT0.le i
    have τ0 : 0 < 2 + T / 2 ^ i := by positivity
    refine int_union (g := fun j => C * Real.exp (-level (u + 2 * Real.log (2 + T / 2 ^ i)) j))
      (fun j => ?_) (fun F => ?_)
    · refine box (e + k * 2 ^ i) (2 ^ i) _ _ ?_ h1 ?_
      · have := level_ge (w := u + 2 * Real.log (2 + T / 2 ^ i)) j
        linarith
      · have : 0 ≤ (k:ℝ) * 2 ^ i := by positivity
        linarith
    · rw [← Finset.mul_sum]
      calc _ ≤ C * (Z * Real.exp (-(u + 2 * Real.log (2 + T / 2 ^ i)))) := by
            gcongr; exact sum _ F
        _ = _ := by
            have e2 : 2 * Real.log (2 + T / 2 ^ i) = Real.log ((2 + T / 2 ^ i) ^ 2) := by
              rw [Real.log_pow]; norm_num
            rw [neg_add, Real.exp_add, e2, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
            simp only [D]
            ring
  have b₂ (i : ℕ) (hi : i ≤ n) :
      X.law.real (⋃ k ∈ K i, ⋃ j, bad i k j) ≤ D / T * 2 ^ i := by
    have hq : 0 < T / 2 ^ i := by positivity
    have hc : ((K i).card : ℝ) ≤ 2 + T / 2 ^ i := by
      simp only [K, Finset.card_range]
      push_cast
      linarith [Nat.floor_le hq.le]
    calc _ ≤ ∑ k ∈ K i, X.law.real (⋃ j, bad i k j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ K i, D / (2 + T / 2 ^ i) ^ 2 := Finset.sum_le_sum fun k _ => b₁ i k hi
      _ = (K i).card * (D / (2 + T / 2 ^ i) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 + T / 2 ^ i) * (D / (2 + T / 2 ^ i) ^ 2) := by gcongr
      _ = D / (2 + T / 2 ^ i) := by field_simp
      _ ≤ D / (T / 2 ^ i) := by gcongr; linarith
      _ = _ := by field_simp
  have b₃ : X.law.real (⋃ i ∈ Finset.range (n + 1), ⋃ k ∈ K i, ⋃ j, bad i k j) ≤ 2 * D := by
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), X.law.real (⋃ k ∈ K i, ⋃ j, bad i k j) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), D / T * 2 ^ i := Finset.sum_le_sum fun i hi =>
          b₂ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      _ = D / T * (2 ^ (n + 1) - 1) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
          norm_num
      _ ≤ D / T * (2 * T) := by
          gcongr
          rw [pow_succ]
          linarith
      _ = _ := by field_simp
  have b₄ : 2 * D ≤ 2 * Z * C * 5 ^ p * Real.exp (-u) := by
    have h5 : (1:ℝ) ≤ 5 ^ p := one_le_pow₀ (by norm_num)
    calc 2 * D = 2 * Z * C * 1 * Real.exp (-u) := by simp only [D]; ring
      _ ≤ _ := by gcongr
  refine (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω => ?_).trans (b₃.trans b₄)
  by_contra hno
  have hZ2 : C * 5 ^ p ≤ 2 * Z * C * 5 ^ p := by
    rw [mul_assoc (2 * Z)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine hω (costs_of_windows ht hA hR hC hZ2 hT hu fun i k j hi hk => ?_)
  by_contra hb
  have hin : i < n + 1 := by
    by_contra c
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (not_lt.1 c)
    linarith
  exact hno (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hin, mem_iUnion₂.2
    ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), mem_iUnion.2 ⟨j, hb⟩⟩⟩)

end OneDiagram

end TetrominoDeposition.Mix.Costs
