/-
Le Chen. L:mix-shell, the sizes of the windows. A power of a logarithm is at most a constant
plus a small multiple of its argument, so a long detour pays for the budget of its window. A
shorter piece of a path has a larger logarithm but a smaller scale. A window that reaches as
far as w has a number of the order of log (2 + w / A²). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Exchange
public import TetrominoDeposition.Mix.Shell.Shape
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Mix.Shell

open Shells.Variables (Band span radius level)

lemma log_two_add {r : ℝ} (hr : 0 ≤ r) : 1 / 2 ≤ Real.log (2 + r) := by
  have h1 := Real.log_le_log two_pos (show (2:ℝ) ≤ 2 + r by linarith)
  linarith [Real.log_two_gt_d9]

/-- A small multiple of r pays for the logarithms of r. -/
theorem absorb (p : ℕ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ V r : ℝ, 1 ≤ V → 0 ≤ r → (B * (V + Real.log (2 + r))) ^ p ≤ K * V ^ p + δ * r := by
  set b := (B * 2) ^ p with hb
  have b0 : 1 ≤ b := one_le_pow₀ (by linarith)
  have hε : 0 < δ / b := by positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := p)).bound hε)
  set M := Real.log (max x₀ 2) ^ p with hM
  have M0 : 0 ≤ M := pow_nonneg (Real.log_nonneg (one_le_two.trans (le_max_right _ _))) _
  refine ⟨b + 2 * δ + b * M, by nlinarith, fun V r hV hr => ?_⟩
  have l0 := log_two_add hr
  have key : Real.log (2 + r) ^ p ≤ M + δ / b * (2 + r) := by
    rcases le_total x₀ (2 + r) with h | h
    · have h1 := hx₀ _ h
      rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith)] at h1
      linarith
    · have h1 : Real.log (2 + r) ≤ Real.log (max x₀ 2) :=
        Real.log_le_log (by linarith) (h.trans (le_max_left _ _))
      have h2 := pow_le_pow_left₀ (by linarith) h1 p
      have h3 : 0 ≤ δ / b * (2 + r) := by positivity
      linarith
  have V1 : 1 ≤ V ^ p := one_le_pow₀ hV
  have h1 : (V + Real.log (2 + r)) ^ p ≤ 2 ^ p * (V ^ p + Real.log (2 + r) ^ p) := by
    rcases le_total V (Real.log (2 + r)) with h | h
    · calc (V + Real.log (2 + r)) ^ p ≤ (2 * Real.log (2 + r)) ^ p := by gcongr; linarith
        _ = 2 ^ p * Real.log (2 + r) ^ p := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
    · calc (V + Real.log (2 + r)) ^ p ≤ (2 * V) ^ p := by gcongr; linarith
        _ = 2 ^ p * V ^ p := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith [pow_nonneg (show 0 ≤ Real.log (2 + r) by linarith) p]
  calc (B * (V + Real.log (2 + r))) ^ p = B ^ p * (V + Real.log (2 + r)) ^ p := mul_pow _ _ _
    _ ≤ B ^ p * (2 ^ p * (V ^ p + Real.log (2 + r) ^ p)) := by gcongr
    _ = b * V ^ p + b * Real.log (2 + r) ^ p := by rw [hb, mul_pow]; ring
    _ ≤ b * V ^ p + b * (M + δ / b * (2 + r)) := by gcongr
    _ = b * V ^ p + (b * M + 2 * δ) * 1 + δ * r := by field_simp; ring
    _ ≤ b * V ^ p + (b * M + 2 * δ) * V ^ p + δ * r := by gcongr
    _ = _ := by ring

variable {A : ℝ → ℝ} {t₀ a K : ℝ}

/-- The error of a shorter piece is at most a multiple of the error of the whole path. -/
theorem shorter (g : Grows A t₀ a K) {p : ℕ} (hp : 1 ≤ p) {h h' T V : ℝ} (hh : h' ≤ h)
    (hT : 0 ≤ T) (hV : 1 ≤ V) :
    A (max h' t₀) * (V + Real.log (2 + T / max 1 h')) ^ p ≤
      (1 + p / a) ^ p * t₀ ^ a * K *
        (A (max h t₀) * (V + Real.log (2 + T / max 1 h)) ^ p) := by
  have t0 := g.first
  have ha := g.exponent
  have K1 := g.const
  have p0 : (0:ℝ) < p := Nat.cast_pos.2 (by omega)
  have m1 : (1:ℝ) ≤ max 1 h := le_max_left _ _
  have m2 : (1:ℝ) ≤ max 1 h' := le_max_left _ _
  have m3 : max 1 h' ≤ max 1 h := max_le_max_left _ hh
  set q := max 1 h / max 1 h' with hq
  have q1 : 1 ≤ q := (one_le_div (by linarith)).2 m3
  have s0 : t₀ ≤ max h' t₀ := le_max_right _ _
  have s1 : max h' t₀ ≤ max h t₀ := max_le_max_right _ hh
  have A1 := g.one _ s0
  have A2 := g.one _ (s0.trans s1)
  have l1 : 0 ≤ Real.log (2 + T / max 1 h) := by
    linarith [log_two_add (show 0 ≤ T / max 1 h by positivity)]
  have lq := Real.log_nonneg q1
  -- the logarithm
  have h1 : Real.log (2 + T / max 1 h') ≤ Real.log q + Real.log (2 + T / max 1 h) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : q * (2 + T / max 1 h) = 2 * q + T / max 1 h' := by rw [hq]; field_simp
    linarith
  have h2 : V + Real.log (2 + T / max 1 h') ≤
      (V + Real.log (2 + T / max 1 h)) * (1 + Real.log q) := by nlinarith
  -- the scale
  have h3 : q ≤ t₀ * (max h t₀ / max h' t₀) := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    have e1 : max 1 h ≤ max h t₀ := max_le (t0.trans (le_max_right _ _)) (le_max_left _ _)
    have e2 : max h' t₀ ≤ t₀ * max 1 h' := by
      refine max_le ?_ (le_mul_of_one_le_right (by linarith) m2)
      exact (le_max_right 1 h').trans (le_mul_of_one_le_left (by linarith) t0)
    calc max 1 h * max h' t₀ ≤ max h t₀ * (t₀ * max 1 h') := by gcongr
      _ = _ := by ring
  have h4 : q ^ a * A (max h' t₀) ≤ t₀ ^ a * K * A (max h t₀) := by
    calc q ^ a * A (max h' t₀) ≤ (t₀ * (max h t₀ / max h' t₀)) ^ a * A (max h' t₀) := by gcongr
      _ = t₀ ^ a * ((max h t₀ / max h' t₀) ^ a * A (max h' t₀)) := by
        rw [Real.mul_rpow (by linarith) (div_nonneg (by linarith) (by linarith)), mul_assoc]
      _ ≤ t₀ ^ a * (K * A (max h t₀)) :=
        mul_le_mul_of_nonneg_left (g.power _ _ s0 s1) (by positivity)
      _ = _ := by ring
  have h5 : (1 + Real.log q) ^ p ≤ (1 + p / a) ^ p * q ^ a := by
    have e1 := Real.log_le_rpow_div (by linarith : 0 ≤ q) (div_pos ha p0)
    have e2 : 1 ≤ q ^ (a / p) := Real.one_le_rpow q1 (by positivity)
    have e3 : 1 + Real.log q ≤ (1 + p / a) * q ^ (a / p) := by
      have : q ^ (a / p) / (a / p) = p / a * q ^ (a / p) := by field_simp
      linarith
    calc (1 + Real.log q) ^ p ≤ ((1 + p / a) * q ^ (a / p)) ^ p := by gcongr
      _ = (1 + p / a) ^ p * q ^ a := by
        rw [mul_pow, ← Real.rpow_natCast (q ^ (a / p)), ← Real.rpow_mul (by linarith),
          div_mul_cancel₀ _ p0.ne']
  set W := V + Real.log (2 + T / max 1 h) with hW
  have W0 : 0 ≤ W := by linarith
  have L0 : 0 ≤ V + Real.log (2 + T / max 1 h') := by
    linarith [log_two_add (show 0 ≤ T / max 1 h' by positivity)]
  calc A (max h' t₀) * (V + Real.log (2 + T / max 1 h')) ^ p
      ≤ A (max h' t₀) * (W * (1 + Real.log q)) ^ p := by gcongr
    _ = A (max h' t₀) * W ^ p * (1 + Real.log q) ^ p := by rw [mul_pow]; ring
    _ ≤ A (max h' t₀) * W ^ p * ((1 + p / a) ^ p * q ^ a) := by gcongr
    _ = (1 + p / a) ^ p * W ^ p * (q ^ a * A (max h' t₀)) := by ring
    _ ≤ (1 + p / a) ^ p * W ^ p * (t₀ ^ a * K * A (max h t₀)) := by gcongr
    _ = _ := by ring

/-- The factor of the number of the window. It is absolute. -/
def windowFactor (t₀ a K : ℝ) : ℝ :=
  (1 + 2 * Real.log (K ^ 2 * t₀ ^ (2 * a))) / a + 4 * Real.log 4

/-- A window that reaches as far as w. -/
theorem window_cover (g : Grows A t₀ a K) (I : Band) {w : ℝ} (hw : 0 ≤ w) :
    ∃ k : ℕ, w ≤ ageReach A t₀ I k ∧ ((k + 1 : ℕ) : ℝ) * Real.log 4 ≤
      windowFactor t₀ a K * Real.log (2 + w / A (max (span I) t₀) ^ 2) := by
  have t0 := g.first
  have ha := g.exponent
  have K1 := g.const
  set α := A (max (span I) t₀)
  have α1 : 1 ≤ α := g.one _ (le_max_right _ _)
  set r := w / α ^ 2 with hr
  have r0 : 0 ≤ r := by positivity
  set N := K ^ 2 * t₀ ^ (2 * a) with hN
  have N1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ K1)
    (Real.one_le_rpow t0 (by linarith))
  have M0 := Real.log_nonneg N1
  have L0 := log_two_add r0
  set L := Real.log (2 + r)
  have g2 := Real.log_two_gt_d9
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set k := ⌈(L + Real.log N) / (2 * a * Real.log 2)⌉₊
  have k1 : (L + Real.log N) / (2 * a * Real.log 2) ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) < (L + Real.log N) / (2 * a * Real.log 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨k, ?_, ?_⟩
  · set s := max (span I) t₀
    set t := max (radius (I.2 + k)) t₀
    have sp : span I ≤ radius I.2 := by
      unfold Shells.Variables.span Shells.Variables.level radius
      exact pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    have sp1 : 1 ≤ span I := by
      unfold Shells.Variables.span radius
      exact one_le_pow₀ one_le_two
    have e2 : radius (I.2 + k) = radius I.2 * 2 ^ k := by unfold radius; rw [pow_add]
    have tk : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have st : s ≤ t := max_le_max_right _ (by
      rw [e2]; exact sp.trans (le_mul_of_one_le_right (by linarith) tk))
    have s1 : 0 < s := by linarith [le_max_right (span I) t₀]
    -- the ratio of the two ages
    have q : (2:ℝ) ^ k ≤ t₀ * (t / s) := by
      rw [← mul_div_assoc, le_div_iff₀ s1]
      have : s ≤ t₀ * span I := max_le (le_mul_of_one_le_left (by linarith) t0)
        (le_mul_of_one_le_right (by linarith) sp1)
      calc (2:ℝ) ^ k * s ≤ 2 ^ k * (t₀ * radius I.2) := by gcongr; exact this.trans (by gcongr)
        _ = t₀ * radius (I.2 + k) := by rw [e2]; ring
        _ ≤ t₀ * t := by gcongr; exact le_max_left _ _
    have pw := g.power s t (le_max_right _ _) st
    have t1 : 0 < t := s1.trans_le st
    have At : 1 ≤ A t := g.one _ (le_max_right _ _)
    have h1 : ((2:ℝ) ^ k) ^ a * α ≤ t₀ ^ a * K * A t := by
      calc ((2:ℝ) ^ k) ^ a * α ≤ (t₀ * (t / s)) ^ a * α := by gcongr
        _ = t₀ ^ a * ((t / s) ^ a * α) := by
          rw [Real.mul_rpow (by linarith) (by positivity), mul_assoc]
        _ ≤ t₀ ^ a * (K * A t) := mul_le_mul_of_nonneg_left pw (by positivity)
        _ = _ := by ring
    have h2 : (((2:ℝ) ^ k) ^ a) ^ 2 * α ^ 2 ≤ N * A t ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      have e3 : N = (t₀ ^ a * K) ^ 2 := by
        rw [hN, mul_pow, ← Real.rpow_natCast (t₀ ^ a), ← Real.rpow_mul (by linarith)]
        push_cast
        ring_nf
      rw [e3, ← mul_pow, ← mul_pow]
      exact this
    have h3 : N * (2 + r) ≤ (((2:ℝ) ^ k) ^ a) ^ 2 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow (by positivity), Real.log_pow]
      rw [div_le_iff₀ (by positivity)] at k1
      push_cast
      linarith
    have h4 : N * (2 + r) * α ^ 2 ≤ N * A t ^ 2 :=
      (mul_le_mul_of_nonneg_right h3 (by positivity)).trans h2
    have h5 : (2 + r) * α ^ 2 ≤ A t ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < N by linarith)
      linarith
    have h6 : w = r * α ^ 2 := by rw [hr]; field_simp
    change w ≤ A t ^ 2
    rw [h6]
    nlinarith [sq_nonneg α]
  · have e1 : (L + Real.log N) / (2 * a * Real.log 2) * Real.log 4 = (L + Real.log N) / a := by
      rw [l4]; field_simp
    have h1 : ((k + 1 : ℕ) : ℝ) * Real.log 4 ≤ (L + Real.log N) / a + 2 * Real.log 4 := by
      rw [← e1]
      push_cast
      nlinarith
    refine h1.trans ?_
    have h2 : Real.log N ≤ 2 * Real.log N * L := by nlinarith
    have h3 : (L + Real.log N) / a ≤ (1 + 2 * Real.log N) / a * L := by
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    have h4 : 2 * Real.log 4 ≤ 4 * Real.log 4 * L := by nlinarith
    unfold windowFactor
    rw [add_mul]
    linarith

lemma windowFactor_ge (g : Grows A t₀ a K) : 1 ≤ windowFactor t₀ a K := by
  have h1 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) g.const)
    (Real.one_le_rpow g.first (show 0 ≤ 2 * a by linarith [g.exponent])))
  have h2 := Real.log_two_gt_d9
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4 : 0 ≤ (1 + 2 * Real.log (K ^ 2 * t₀ ^ (2 * a))) / a :=
    div_nonneg (by linarith) g.exponent.le
  unfold windowFactor
  linarith

end TetrominoDeposition.Mix.Shell
