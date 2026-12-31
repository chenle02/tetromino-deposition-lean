/-
Le Chen. L:mix-nesting, the price of one piece. With q = W T / max(1,h) for a piece of
duration h, the budget of its shell is at most a multiple of q^κ times the budget at T, and
its scale is at most a multiple of q^(-a) times the scale of T. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Sizes
public import TetrominoDeposition.Shells.Variables.Partition
import TetrominoDeposition.Speed.RandomSlopeZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Shells.Variables (toll)

/-- The scale grows at most like the root of the age. This follows from convexity alone. -/
lemma scale_root {S : Type*} [MeasurableSpace S] (X : Diagram S) {s t a b : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (ha : IsScale X s a) (hb : IsScale X t b) : b ^ 2 * s ≤ a ^ 2 * t := by
  have a0 : 0 < a := zero_lt_one.trans_le ha.1
  have b0 : 0 < b := zero_lt_one.trans_le hb.1
  have t0 := hs.trans_le hst
  have hab := scale_mono X hs hst ha hb
  have h := (Speed.speed_convex X).2 (mem_univ (1 / a)) (mem_univ 0) (div_nonneg a0.le b0.le)
    (sub_nonneg.2 ((div_le_one b0).2 hab)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [show a / b * (1 / a) = 1 / b by field_simp] at h
  have h1 : X.speed (1 / b) - X.speed 0 ≤ a / b * (X.speed (1 / a) - X.speed 0) := by linarith
  have ea : X.speed (1 / a) - X.speed 0 = a / s := (eq_div_iff hs.ne').2 (by linarith [ha.2])
  have eb : X.speed (1 / b) - X.speed 0 = b / t := (eq_div_iff t0.ne').2 (by linarith [hb.2])
  rw [ea, eb, div_mul_div_comm, div_le_div_iff₀ t0 (mul_pos b0 hs)] at h1
  linarith

/-- The scale grows at most like the root. -/
def Slow (A : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∀ s t : ℝ, t₀ ≤ s → s ≤ t → A t ^ 2 * s ≤ A s ^ 2 * t

lemma scale_slow {S : Type*} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ} {t₀ : ℝ}
    (h0 : 1 ≤ t₀) (hA : ScaleFrom X t₀ A) : Slow A t₀ := fun s t hs hst =>
  scale_root X (by linarith) hst (hA s hs) (hA t (hs.trans hst))

variable {A : ℝ → ℝ} {t₀ a K κ W Z r s h T w ρ : ℝ}

lemma Slow.window (sl : Slow A t₀) (g : Grows A t₀ a K) (hT : t₀ ≤ T) (hW : 1 ≤ W) :
    A (W * T) ≤ W * A T := by
  have T0 : 0 < T := by linarith [g.first]
  have hWT : T ≤ W * T := le_mul_of_one_le_left T0.le hW
  have A1 := g.one T hT
  have A2 := g.one _ (hT.trans hWT)
  have h1 : A (W * T) ^ 2 ≤ W * A T ^ 2 := by
    refine le_of_mul_le_mul_right ?_ T0
    linarith [sl T (W * T) hT hWT]
  have h2 : W * A T ^ 2 ≤ (W * A T) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hW two_ne_zero) (by positivity)
  exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 (h1.trans h2)

/-- The scale of a piece against the scale of T. -/
lemma scale_price (sl : Slow A t₀) (g : Grows A t₀ a K) (hT : t₀ ≤ T) (hW : 1 ≤ W)
    (hh : h ≤ W * T) :
    A (max h t₀) ≤ t₀ ^ a * K * W * A T * (W * T / max 1 h) ^ (-a) := by
  have h1 := g.first
  have T0 : 0 < T := by linarith
  have hWT : T ≤ W * T := le_mul_of_one_le_left T0.le hW
  have m0 : 0 < max 1 h := lt_max_of_lt_left one_pos
  have n0 : 0 < max h t₀ := lt_max_of_lt_right (by linarith)
  have hn : max h t₀ ≤ W * T := max_le hh (hT.trans hWT)
  have K1 := g.const
  have q0 : 0 < W * T / max 1 h := by positivity
  have k1 := g.power _ _ (le_max_right h t₀) hn
  have k2 := sl.window g hT hW
  have k3 : W * T / max 1 h ≤ t₀ * (W * T / max h t₀) := by
    rw [mul_div_assoc', div_le_div_iff₀ m0 n0]
    have : max h t₀ ≤ t₀ * max 1 h := max_le
      ((le_max_right 1 h).trans (le_mul_of_one_le_left m0.le h1))
      (le_mul_of_one_le_right (by linarith) (le_max_left _ _))
    calc W * T * max h t₀ ≤ W * T * (t₀ * max 1 h) := by gcongr
      _ = _ := by ring
  have k4 : (W * T / max 1 h) ^ a ≤ t₀ ^ a * (W * T / max h t₀) ^ a := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    exact Real.rpow_le_rpow q0.le k3 g.exponent.le
  have A0 := g.one _ (le_max_right h t₀)
  have p0 : 0 < (W * T / max 1 h) ^ a := by positivity
  rw [Real.rpow_neg q0.le, ← div_eq_mul_inv, le_div_iff₀ p0]
  calc A (max h t₀) * (W * T / max 1 h) ^ a
      ≤ A (max h t₀) * (t₀ ^ a * (W * T / max h t₀) ^ a) := by gcongr
    _ = t₀ ^ a * ((W * T / max h t₀) ^ a * A (max h t₀)) := by ring
    _ ≤ t₀ ^ a * (K * (W * A T)) := by
        refine mul_le_mul_of_nonneg_left (k1.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

/-- The factor of the budgets. -/
def budgetFactor (κ W : ℝ) : ℝ := W ^ κ + 3 ^ κ / κ + 1 / κ + 1

lemma budgetFactor_ge (hκ : 0 < κ) (hW : 1 ≤ W) : 1 ≤ budgetFactor κ W := by
  unfold budgetFactor
  have : 0 ≤ W ^ κ + 3 ^ κ / κ + 1 / κ := by positivity
  linarith

lemma allowance_ge (hκ : 0 < κ) (hZ : 1 ≤ Z) (hr : 0 < r) (hs : 0 < s) :
    1 ≤ shellAllowance κ Z r s := by
  refine one_le_mul_of_one_le_of_one_le hZ (Real.one_le_rpow ?_ hκ.le)
  rcases le_total r s with h | h
  · exact le_max_of_le_left ((one_le_div hr).2 h)
  · exact le_max_of_le_right ((one_le_div hs).2 h)

/-- **The budget of a piece** against the budget at T. Here s is the length of the shell, h the
duration of the piece, and w the distance of its nearer end. -/
theorem budget_price (sl : Slow A t₀) (g : Grows A t₀ a K) (hκ : 0 < κ) (hW : 1 ≤ W) (hZ : 1 ≤ Z)
    (hr : 1 ≤ r) (hT : t₀ ≤ T) (hs : 1 ≤ s) (hhs : h ≤ s) (hh : h ≤ W * T)
    (hsW : s ≤ W * max T r) (hρ : 1 ≤ ρ) (w0 : 0 ≤ w)
    (hw : w ≤ (ρ - 1) * A T ^ 2) :
    shellAllowance κ Z r s + Real.log (2 + s / max 1 h) + Real.log (2 + w / A (max s t₀) ^ 2) ≤
      budgetFactor κ W * (shellAllowance κ Z r T + Real.log (2 + ρ)) *
        (W * T / max 1 h) ^ κ := by
  have t1 := g.first
  have T0 : 0 < T := by linarith
  have r0 : 0 < r := by linarith
  have s0 : 0 < s := by linarith
  have hWT : T ≤ W * T := le_mul_of_one_le_left T0.le hW
  obtain ⟨m, hm⟩ : ∃ m, m = max 1 h := ⟨_, rfl⟩
  have m1 : 1 ≤ m := hm ▸ le_max_left _ _
  have m0 : 0 < m := by linarith
  have ms : m ≤ s := hm ▸ max_le hs hhs
  have mT : m ≤ W * T := hm ▸ max_le (by linarith) hh
  rw [← hm]
  obtain ⟨q, hq⟩ : ∃ q, q = W * T / m := ⟨_, rfl⟩
  have q1 : 1 ≤ q := hq ▸ (one_le_div m0).2 mT
  have qm : q * m = W * T := by rw [hq]; field_simp
  rw [← hq]
  obtain ⟨x, hx⟩ : ∃ x, x = max (T / r) (r / T) := ⟨_, rfl⟩
  have xT : max T r ≤ x * T := by
    refine max_le ?_ ?_
    · refine le_mul_of_one_le_left T0.le ?_
      rcases le_total r T with h | h
      · exact hx ▸ le_max_of_le_left ((one_le_div r0).2 h)
      · exact hx ▸ le_max_of_le_right ((one_le_div T0).2 h)
    · rw [← div_le_iff₀ T0, hx]
      exact le_max_right _ _
  have x1 : 1 ≤ x := le_of_mul_le_mul_right (by linarith [(le_max_left T r).trans xT]) T0
  have xr : max T r ≤ x * r := by
    refine max_le ?_ (le_mul_of_one_le_left r0.le x1)
    rw [← div_le_iff₀ r0, hx]
    exact le_max_left _ _
  have v0 : shellAllowance κ Z r T = Z * x ^ κ := by rw [shellAllowance, hx]
  obtain ⟨v, hv⟩ : ∃ v, v = shellAllowance κ Z r T := ⟨_, rfl⟩
  have xk : 1 ≤ x ^ κ := Real.one_le_rpow x1 hκ.le
  have qk : 1 ≤ q ^ κ := Real.one_le_rpow q1 hκ.le
  have vx : x ^ κ ≤ v := by
    rw [hv, v0]
    exact le_mul_of_one_le_left (by linarith) hZ
  have v1 : 1 ≤ v := xk.trans vx
  -- the allowance of the shell
  have b1 : shellAllowance κ Z r s ≤ W ^ κ * v * q ^ κ := by
    have k1 : max (s / r) (r / s) ≤ W * x * q := by
      refine max_le ?_ ?_
      · rw [div_le_iff₀ r0]
        calc s ≤ W * (x * r) := hsW.trans (by gcongr)
          _ = W * x * r * 1 := by ring
          _ ≤ W * x * r * q := by gcongr
          _ = _ := by ring
      · rw [div_le_iff₀ s0]
        calc r ≤ x * T := (le_max_right _ _).trans xT
          _ ≤ x * (W * T) := by gcongr
          _ = 1 * (x * q * m) := by rw [mul_assoc, qm, one_mul]
          _ ≤ W * (x * q * s) := by gcongr
          _ = _ := by ring
    rw [shellAllowance, hv, v0]
    calc Z * max (s / r) (r / s) ^ κ ≤ Z * (W * x * q) ^ κ := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring
  -- the length of the shell against the piece
  have b2 : Real.log (2 + s / m) ≤ 3 ^ κ / κ * v * q ^ κ := by
    have k1 : s / m ≤ x * q := by
      rw [div_le_iff₀ m0, mul_assoc, qm]
      calc s ≤ W * (x * T) := hsW.trans (by gcongr)
        _ = _ := by ring
    have k2 : 1 ≤ x * q := one_le_mul_of_one_le_of_one_le x1 q1
    calc Real.log (2 + s / m) ≤ Real.log (3 * (x * q)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ ≤ (3 * (x * q)) ^ κ / κ := Real.log_le_rpow_div (by positivity) hκ
      _ = 3 ^ κ / κ * x ^ κ * q ^ κ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ _ := by gcongr
  -- the distance of the nearer end
  have b3 : Real.log (2 + w / A (max s t₀) ^ 2) ≤ (Real.log (2 + ρ) + 1 / κ * v) * q ^ κ := by
    have A1 := g.one _ (le_max_right s t₀)
    have k1 : A T ^ 2 ≤ q * A (max s t₀) ^ 2 := by
      rcases le_total T (max s t₀) with h | h
      · have h1 := g.mono hT (le_max_right s t₀) h
        have h2 := pow_le_pow_left₀ (by linarith [g.one T hT]) h1 2
        exact h2.trans (le_mul_of_one_le_left (by positivity) q1)
      · have h1 := sl _ _ (le_max_right s t₀) h
        have h2 : m ≤ max s t₀ := ms.trans (le_max_left _ _)
        refine le_of_mul_le_mul_right ?_ m0
        calc A T ^ 2 * m ≤ A T ^ 2 * max s t₀ := by gcongr
          _ ≤ A (max s t₀) ^ 2 * T := h1
          _ ≤ A (max s t₀) ^ 2 * (W * T) := by gcongr
          _ = _ := by rw [← qm]; ring
    have k2 : w / A (max s t₀) ^ 2 ≤ (ρ - 1) * q := by
      rw [div_le_iff₀ (by positivity), mul_assoc]
      exact hw.trans (mul_le_mul_of_nonneg_left k1 (by linarith))
    have k3 : Real.log (2 + w / A (max s t₀) ^ 2) ≤ Real.log ((2 + ρ) * q) := by
      have k0 : 0 ≤ w / A (max s t₀) ^ 2 := by positivity
      exact Real.log_le_log (by linarith) (by linarith)
    have k4 := Real.log_le_rpow_div (show 0 ≤ q by linarith) hκ
    rw [Real.log_mul (by positivity) (by positivity)] at k3
    have k5 : Real.log (2 + ρ) ≤ Real.log (2 + ρ) * q ^ κ :=
      le_mul_of_one_le_right (Real.log_nonneg (by linarith)) qk
    have k6 : q ^ κ / κ ≤ 1 / κ * v * q ^ κ := by
      calc q ^ κ / κ = 1 / κ * 1 * q ^ κ := by ring
        _ ≤ _ := by gcongr
    linarith
  rw [← hv]
  have l0 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have b4 : W ^ κ * v + 3 ^ κ / κ * v + (Real.log (2 + ρ) + 1 / κ * v) ≤
      budgetFactor κ W * (v + Real.log (2 + ρ)) := by
    have k1 : 0 ≤ (W ^ κ + 3 ^ κ / κ + 1 / κ) * Real.log (2 + ρ) := by positivity
    unfold budgetFactor
    linarith
  have := mul_le_mul_of_nonneg_right b4 (show 0 ≤ q ^ κ by linarith)
  linarith

/-- **The error of a piece** is a multiple of the square of its toll. -/
theorem error_price (sl : Slow A t₀) (g : Grows A t₀ a K) {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hκ : 0 < κ) (hk : κ * k ≤ a / 2) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hr : 1 ≤ r) (hT : t₀ ≤ T)
    (hs : 1 ≤ s) (hhs : h ≤ s) (hh : h ≤ W * T) (hsW : s ≤ W * max T r) (hρ : 1 ≤ ρ)
    (w0 : 0 ≤ w) (hw : w ≤ (ρ - 1) * A T ^ 2) :
    C * A (max h t₀) * (shellAllowance κ Z r s + Real.log (2 + s / max 1 h) +
      Real.log (2 + w / A (max s t₀) ^ 2)) ^ k ≤
        C * (t₀ ^ a * K * W) * budgetFactor κ W ^ k * (A T *
          (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k) * toll (W * T) (a / 4) h ^ 2 := by
  have h1 := scale_price sl g hT hW hh
  have h2 := budget_price sl g hκ hW hZ hr hT hs hhs hh hsW hρ w0 hw
  have t1 := g.first
  have T0 : 0 < T := by linarith
  have m0 : 0 < max 1 h := lt_max_of_lt_left one_pos
  have hWT : T ≤ W * T := le_mul_of_one_le_left T0.le hW
  have V0 := allowance_ge hκ hZ (by linarith : 0 < r) (by linarith : 0 < s)
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have l1 := log_two_add (show 0 ≤ s / max 1 h by positivity)
  have l2 := log_two_add (show 0 ≤ w / A (max s t₀) ^ 2 by positivity)
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have B1 := budgetFactor_ge hκ hW
  have q1 : 1 ≤ W * T / max 1 h := (one_le_div m0).2 (max_le (by linarith) hh)
  have e : toll (W * T) (a / 4) h = (W * T / max 1 h) ^ (-(a / 4)) := by
    rw [toll, Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), inv_div]
  rw [e]
  set q := W * T / max 1 h
  set L := shellAllowance κ Z r T + Real.log (2 + ρ)
  have q0 : 0 < q := by linarith
  have L0 : 0 ≤ L := by linarith
  have AT := g.one T hT
  have K1 := g.const
  have p1 : (q ^ (-(a / 4))) ^ 2 = q ^ (-(a / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    norm_num
    ring_nf
  have p2 : q ^ (-a) * (q ^ κ) ^ k ≤ q ^ (-(a / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    exact Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
  have h3 := pow_le_pow_left₀ (by linarith) h2 k
  rw [p1]
  calc C * A (max h t₀) * _ ^ k
      ≤ C * (t₀ ^ a * K * W * A T * q ^ (-a)) * (budgetFactor κ W * L * q ^ κ) ^ k := by
        gcongr
    _ = C * (t₀ ^ a * K * W) * budgetFactor κ W ^ k * (A T * L ^ k) *
        (q ^ (-a) * (q ^ κ) ^ k) := by ring
    _ ≤ _ := by gcongr

/-- A point costs at most the same, since the scale of T is at least a power of T. -/
lemma point_price (g : Grows A t₀ a K) (hT : t₀ ≤ T) (hW : 1 ≤ W) :
    1 ≤ (t₀ ^ a * K * W ^ a) * A T * toll (W * T) (a / 4) 0 ^ 2 := by
  have t1 := g.first
  have ha := g.exponent
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ W * T := one_le_mul_of_one_le_of_one_le hW (t1.trans hT)
  have T2 : 0 < W * T := by linarith
  have h1 := g.power t₀ T le_rfl hT
  have h2 := g.one t₀ le_rfl
  have h3 : (W * T) ^ a ≤ t₀ ^ a * K * W ^ a * A T := by
    have e : (W * T) ^ a = W ^ a * t₀ ^ a * (T / t₀) ^ a := by
      rw [Real.mul_rpow (by linarith) T0.le, Real.div_rpow T0.le (by linarith)]
      have : 0 < t₀ ^ a := by positivity
      field_simp
    rw [e]
    calc W ^ a * t₀ ^ a * (T / t₀) ^ a = W ^ a * t₀ ^ a * ((T / t₀) ^ a * 1) := by ring
      _ ≤ W ^ a * t₀ ^ a * ((T / t₀) ^ a * A t₀) := by gcongr
      _ ≤ W ^ a * t₀ ^ a * (K * A T) := by gcongr
      _ = _ := by ring
  have h4 : toll (W * T) (a / 4) 0 ^ 2 = (W * T) ^ (-(a / 2)) := by
    rw [toll, max_eq_left zero_le_one, one_div, Real.inv_rpow T2.le, ← Real.rpow_neg T2.le,
      ← Real.rpow_natCast, ← Real.rpow_mul T2.le]
    norm_num
    ring_nf
  rw [h4]
  calc 1 ≤ (W * T) ^ (a / 2) := Real.one_le_rpow T1 (by positivity)
    _ = (W * T) ^ a * (W * T) ^ (-(a / 2)) := by
      rw [← Real.rpow_add T2]
      ring_nf
    _ ≤ _ := by gcongr

end TetrominoDeposition.Mix.Shell
