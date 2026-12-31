/-
Le Chen. **L:mix-nesting, the upper bound of E:mix-59**, once T is large. With t = T^(a/4), a
piece is short if it lasts less than t². There are at most a multiple of t pieces, so that all
stays, the shifts at the points and the loss of duration cost at most a multiple of t³, which
is less than the scale of T. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Charges
public import TetrominoDeposition.Mix.Shell.Glide
import TetrominoDeposition.Mix.Shell.NestedLower
import TetrominoDeposition.Mix.Shell.Windows
import TetrominoDeposition.Shells.Variables.TotalLower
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
open Cell (AxisZ)
open Shells (History Layer ZeroOption RegularAxis IsLayer Endpoints time)
open Shells.Variables (Band span kappa toll divide totalCharge totalCharge_ge)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ}
  {t₀ a K qs lam ε C G κ W Z r T ρ Λ t : ℝ} {k : ℕ} {Y : AxisZ}

/-- The error of a long piece, before the scale and the budget. -/
def pieceError (t₀ a K C κ W : ℝ) (k : ℕ) : ℝ := C * (t₀ ^ a * K * W) * budgetFactor κ W ^ k

/-- The largest budget of a piece in the window. -/
def topBudget (κ W Z r T ρ : ℝ) : ℝ :=
  budgetFactor κ W * (shellAllowance κ Z r T + Real.log (2 + ρ)) * (W * T) ^ κ

/-- The number of pieces is at most this factor times t. -/
def countFactor (a W : ℝ) : ℝ := totalCharge (a / 4) * W ^ (a / 4)

lemma piece_budget (sl : Slow A t₀) (g : Grows A t₀ a K) (hκ : 0 < κ) (hW : 1 ≤ W) (hZ : 1 ≤ Z)
    (hr : 1 ≤ r) (hT : t₀ ≤ T) (hρ : 1 ≤ ρ) {s h w : ℝ} (hs : 1 ≤ s) (hhs : h ≤ s)
    (hh : h ≤ W * T) (hsW : s ≤ W * max T r) (w0 : 0 ≤ w) (hw : w ≤ (ρ - 1) * A T ^ 2) :
    shellAllowance κ Z r s + Real.log (2 + s / max 1 h) + Real.log (2 + w / A (max s t₀) ^ 2) ≤
      topBudget κ W Z r T ρ := by
  have T0 : 0 < T := by linarith [g.first]
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have B1 := budgetFactor_ge hκ hW
  refine (budget_price sl g hκ hW hZ hr hT hs hhs hh hsW hρ w0 hw).trans ?_
  unfold topBudget
  have : W * T / max 1 h ≤ W * T := div_le_self (by positivity) (le_max_left _ _)
  gcongr

/-- The scale of T is at least a multiple of t⁴. -/
lemma scale_large (g : Grows A t₀ a K) (hT : t₀ ≤ T) (ht : t = T ^ (a / 4)) :
    t ^ 4 ≤ K * t₀ ^ a * A T := by
  have f1 := g.first
  have ha := g.exponent
  have K1 := g.const
  have T0 : 0 < T := by linarith
  have h1 := g.power t₀ T le_rfl hT
  have h2 := g.one t₀ le_rfl
  have e1 : t ^ 4 = T ^ a := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul T0.le]
    norm_num
  have e2 : T ^ a = t₀ ^ a * (T / t₀) ^ a := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    congr 1
    field_simp
  rw [e1, e2]
  calc t₀ ^ a * (T / t₀) ^ a = t₀ ^ a * ((T / t₀) ^ a * 1) := by ring
    _ ≤ t₀ ^ a * ((T / t₀) ^ a * A t₀) := by gcongr
    _ ≤ t₀ ^ a * (K * A T) := by gcongr
    _ = _ := by ring

lemma budget_triple {v : ℝ} (hv : 1 ≤ v) (hρ : 1 ≤ ρ) :
    (v + Real.log (2 + 6 * ρ)) ^ k ≤ 3 ^ k * (v + Real.log (2 + ρ)) ^ k := by
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have l6 : 0 ≤ Real.log (2 + 6 * ρ) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 6 * ρ) ≤ Real.log (6 * (2 + ρ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h3 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.exp_one_gt_d9
    nlinarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

/-- The bounds for the pieces, from those of the shells, once T is large. -/
theorem leaves (sl : Slow A t₀) (g : Grows A t₀ a K) (hC : 1 ≤ C) (hG : 1 ≤ G) (Λ0 : 0 ≤ Λ)
    (hk1 : 1 ≤ k) (hκ : 0 < κ) (hk : κ * k ≤ a / 2) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hr : 1 ≤ r)
    (hT : t₀ ≤ T) (H : ∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y)
    (hρ : 1 ≤ ρ) (q0 : 0 < qs) (t1 : 1 ≤ t) (t4 : t ^ 4 ≤ T) (c1 : 4 ≤ qs * t ^ 2)
    (c4 : C * topBudget κ W Z r T (6 * ρ) ^ k ≤ t ^ 2)
    (c5 : Real.log (2 + W * max T r) ≤ t ^ 2)
    (c6 : Real.log (2 + (6 * ρ - 1) * A T ^ 2) ≤ t ^ 2) :
    ShortLeaf X (-(W * max T r)) (W * max T r) (t ^ 2) (10 * G * t ^ 2 + 2 * Λ + 2)
      ((6 * ρ - 1) * A T ^ 2) Y ∧
    LongLeaf X lam ε (pieceError t₀ a K C κ W k * (A T *
      (shellAllowance κ Z r T + Real.log (2 + 6 * ρ)) ^ k)) (W * T) (a / 4) (-(W * max T r))
      (W * max T r) (W * T) (t ^ 2) (3 / 4 * qs) ((6 * ρ - 1) * A T ^ 2) Y := by
  have f1 := g.first
  have ha := g.exponent
  have K1 := g.const
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ W * T := one_le_mul_of_one_le_of_one_le hW (f1.trans hT)
  have AT := g.one T hT
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have l6 : 0 ≤ Real.log (2 + 6 * ρ) := Real.log_nonneg (by linarith)
  have B1 := budgetFactor_ge hκ hW
  have hU : 1 ≤ W * max T r := one_le_mul_of_one_le_of_one_le hW (hr.trans (le_max_right _ _))
  obtain ⟨R, hR⟩ : ∃ R, R = (6 * ρ - 1) * A T ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = topBudget κ W Z r T (6 * ρ) := ⟨_, rfl⟩
  have V1 : 1 ≤ V := by
    rw [hV]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le B1 (by linarith))
      (Real.one_le_rpow T1 hκ.le)
  rw [← hV] at c4
  have Vt : V ≤ t ^ 2 := by
    have h1 : V ≤ V ^ k := le_self_pow₀ V1 (by omega)
    exact (h1.trans (le_mul_of_one_le_left (by positivity) hC)).trans c4
  have budget {I : Band} {c e : Layer} (hi : InShell X I c e)
      (h1 : -(W * max T r) ≤ X.α * time c) (h2 : X.α * time e ≤ W * max T r)
      (h3 : ageBetween X c e ≤ W * T) {w : ℝ} (w0 : 0 ≤ w) (hwR : w ≤ R) :
      shellAllowance κ Z r (span I) + Real.log (2 + span I / max 1 (ageBetween X c e)) +
        Real.log (2 + w / A (max (span I) t₀) ^ 2) ≤ V := by
    rw [hV]
    exact piece_budget sl g hκ hW hZ hr hT (by linarith) (span_ge I) (shell_length hi).2 h3
      (span_window hi hU h1 h2) w0 (hR ▸ hwR)
  have short : ShortLeaf X (-(W * max T r)) (W * max T r) (t ^ 2)
      (10 * G * t ^ 2 + 2 * Λ + 2) R Y := by
    intro I c e hc he hi h1 h2 h3 i hiR
    obtain ⟨p, hp, -, cp⟩ := (H I).stay c e hc he hi i
    refine ⟨p, hp, cp.trans ?_⟩
    have s1 := span_ge I
    have h4 : ageBetween X c e ≤ W * T := by
      refine h3.trans ((pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 4)).trans (t4.trans ?_))
      exact le_mul_of_one_le_left T0.le hW
    have h5 := budget hi h1 h2 h4 (abs_nonneg (i:ℝ)) hiR
    have h6 := log_two_add (show 0 ≤ span I / max 1 (ageBetween X c e) by positivity)
    have h7 := log_two_add (show 0 ≤ |(i:ℝ)| / A (max (span I) t₀) ^ 2 by positivity)
    have h8 : Real.log (2 + span I) ≤ t ^ 2 := (Real.log_le_log (by linarith)
      (by linarith [span_window hi hU h1 h2])).trans c5
    have h9 : Real.log (2 + |(i:ℝ)|) ≤ t ^ 2 := (Real.log_le_log (by positivity)
      (by rw [← hR]; linarith)).trans c6
    calc G * _ ≤ G * (10 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by linarith
  have long : LongLeaf X lam ε (pieceError t₀ a K C κ W k * (A T *
      (shellAllowance κ Z r T + Real.log (2 + 6 * ρ)) ^ k)) (W * T) (a / 4) (-(W * max T r))
      (W * max T r) (W * T) (t ^ 2)
      (3 / 4 * qs) R Y := by
    intro I c e hc he hi h1 h2 h3 h4 i j hiR hij
    have w0 : 0 ≤ min |(i:ℝ)| |(j:ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
    have wR : min |(i:ℝ)| |(j:ℝ)| ≤ R := min_le_of_left_le hiR
    have h5 := budget hi h1 h2 h3 w0 wR
    have h6 := log_two_add (show 0 ≤ span I / max 1 (ageBetween X c e) by
      have := span_ge I
      positivity)
    have h7 := log_two_add (show 0 ≤ min |(i:ℝ)| |(j:ℝ)| / A (max (span I) t₀) ^ 2 by
      positivity)
    have h8 := allowance_ge hκ hZ (by linarith : 0 < r)
      (zero_lt_one.trans_le (span_ge I))
    have up := (H I).upper c e hc he hi i j
    simp only [costBudget, sub_zero] at up
    obtain ⟨p, hp, cp⟩ := up (hij.trans (by
      have := mul_le_mul_of_nonneg_left h4 q0.le
      linarith)) (le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) h5 k) (by linarith)) (c4.trans h4))
    refine ⟨p, hp, cp.trans (add_le_add_right ?_ _)⟩
    exact error_price sl g (by linarith) hκ hk hW hZ hr hT (span_ge I) (shell_length hi).2 h3
      (span_window hi hU h1 h2) (by linarith) w0 (hR ▸ wR)
  rw [← hR]
  exact ⟨short, long⟩

/-- **The third line of E:mix-59** for one field and one pair of sites, from bounds that hold once
T is large. -/
theorem nested_upper (hY : RegularAxis Y) (sl : Slow A t₀) (g : Grows A t₀ a K) (hl : 0 ≤ lam)
    (hΛ : lam ≤ Λ) (hΛ' : kappa X.speed lam ≤ Λ)
    (lip : ∀ h s x y : ℝ, 0 ≤ h → 0 ≤ s → |costShape X lam h x - costShape X lam s y| ≤
      kappa X.speed lam * |h - s| + lam * |x - y|)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hC : 1 ≤ C) (hG : 1 ≤ G) (hk1 : 1 ≤ k) (hκ : 0 < κ)
    (hk : κ * k ≤ a / 2) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hr : 1 ≤ r) (hT : t₀ ≤ T)
    (H : ∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y)
    (hρ : 1 ≤ ρ) (q0 : 0 < qs) (ht : t = T ^ (a / 4)) (t1 : 1 ≤ t) (t4 : t ^ 4 ≤ T)
    (c1 : 4 ≤ qs * t ^ 2) (c2 : 4 * countFactor a W * W ≤ t)
    (c3 : countFactor a W * (K * t₀ ^ a) ≤ t) (c4 : C * topBudget κ W Z r T (6 * ρ) ^ k ≤ t ^ 2)
    (c5 : Real.log (2 + W * max T r) ≤ t ^ 2)
    (c6 : Real.log (2 + (6 * ρ - 1) * A T ^ 2) ≤ t ^ 2)
    (o : ZeroOption) (b d : Layer) (hb : IsLayer o b) (hd : IsLayer o d)
    (hw : InWindow X W T r b d) (hh : T / W ≤ ageBetween X b d) (x y : ℤ)
    (hx : |(x:ℝ)| ≤ (ρ - 1) * A T ^ 2) (hy : |(y:ℝ)| ≤ (ρ - 1) * A T ^ 2)
    (hxy : |(y:ℝ) - x| ≤ qs * ageBetween X b d / 2) :
    ∃ p, Endpoints Y o b d x y p ∧ historyCost X p ≤
      (1 + ε) * costShape X lam (ageBetween X b d) ((y:ℝ) - x) +
        (pieceError t₀ a K C κ W k * 3 ^ k * totalCharge (a / 4) +
          (10 * G + 6 * Λ + 2) * countFactor a W * (K * t₀ ^ a)) * A T *
          (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k := by
  have f1 := g.first
  have ha := g.exponent
  have K1 := g.const
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ W * T := one_le_mul_of_one_le_of_one_le hW (f1.trans hT)
  have γ0 : 0 < a / 4 := by positivity
  have AT := g.one T hT
  have Λ0 : 0 ≤ Λ := hl.trans hΛ
  have ch := totalCharge_ge γ0
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have l6 : 0 ≤ Real.log (2 + 6 * ρ) := Real.log_nonneg (by linarith)
  have B1 := budgetFactor_ge hκ hW
  have hU : 1 ≤ W * max T r := one_le_mul_of_one_le_of_one_le hW (hr.trans (le_max_right _ _))
  obtain ⟨m, hm⟩ : ∃ m, m = countFactor a W := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by
    rw [hm]
    exact one_le_mul_of_one_le_of_one_le ch (Real.one_le_rpow hW γ0.le)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = K * t₀ ^ a := ⟨_, rfl⟩
  have K₀1 : 1 ≤ K₀ := by
    rw [hK₀]
    exact one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow f1 ha.le)
  rw [← hm] at c2 c3
  rw [← hK₀] at c3
  obtain ⟨B, hB⟩ : ∃ B, B = A T := ⟨_, rfl⟩
  have B0 : 1 ≤ B := hB ▸ AT
  have t0 : 0 < t := by linarith
  -- the scale of T is at least a multiple of t⁴
  have tA : t ^ 4 ≤ K₀ * B := by
    rw [hK₀, hB]
    exact scale_large g hT ht
  have t3A : t ^ 3 ≤ K₀ * B := (pow_le_pow_right₀ t1 (by norm_num)).trans tA
  have mt : m * t ≤ B := by
    refine le_of_mul_le_mul_left ?_ (show 0 < K₀ by linarith)
    calc K₀ * (m * t) = m * K₀ * t := by ring
      _ ≤ t * t := by gcongr
      _ = t ^ 2 := by ring
      _ ≤ t ^ 4 := pow_le_pow_right₀ t1 (by norm_num)
      _ ≤ _ := tA
  -- the bounds for the pieces
  obtain ⟨R, hR⟩ : ∃ R, R = (6 * ρ - 1) * A T ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = pieceError t₀ a K C κ W k * (A T *
    (shellAllowance κ Z r T + Real.log (2 + 6 * ρ)) ^ k) := ⟨_, rfl⟩
  have E₀ : 0 ≤ pieceError t₀ a K C κ W k := by unfold pieceError; positivity
  have E0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨short, long⟩ := leaves sl g hC hG Λ0 hk1 hκ hk hW hZ hr hT H hρ q0 t1 t4 c1 c4 c5 c6
  rw [← hR, ← hE] at long
  rw [← hR] at short
  -- the division of the interval
  obtain ⟨h, eh⟩ : ∃ h, h = ageBetween X b d := ⟨_, rfl⟩
  rw [← eh] at hh hxy ⊢
  have e : time (rescale X.α d) - time (rescale X.α b) = h := by
    rw [time_rescale, time_rescale, eh, ageBetween, mul_sub]
  have hbig : 4 * m * t ^ 3 ≤ h := by
    refine le_trans ?_ hh
    rw [le_div_iff₀ (by linarith)]
    calc 4 * m * t ^ 3 * W = 4 * m * W * t ^ 3 := by ring
      _ ≤ t * t ^ 3 := by gcongr
      _ = t ^ 4 := by ring
      _ ≤ T := t4
  have mt3 : 0 < m * t ^ 3 := by positivity
  have h0 : 0 < h := by linarith
  have bd : b ≤ d := by
    refine (Shells.Variables.earlier ?_).le
    have : 0 < X.α * (time d - time b) := by rw [eh, ageBetween] at h0; exact h0
    exact sub_pos.1 (pos_of_mul_pos_right this X.pos.le)
  have hhT : h ≤ W * T := eh ▸ hw.2.2
  obtain ⟨w, part, hw'⟩ := divide T1 γ0 (rescale_layer X.α hb) (rescale_layer X.α hd)
    (rescale_mono X.pos bd) (by rw [e]; exact hhT)
  obtain ⟨J, L, μ, j1, j2, j3, j4, j5, j6, go⟩ := glide hY hl hε hε' (by linarith) γ0 E0
    (sq_nonneg t) (by
      have : 0 ≤ 10 * G * t ^ 2 := by positivity
      linarith : 2 * lam + 2 ≤ 10 * G * t ^ 2 + 2 * Λ + 2) short long part hw.1 hw.2.1
    (by rw [e]; exact hhT)
  rw [e] at j3 j4 go
  rw [rescale_back X.pos.ne', rescale_back X.pos.ne'] at go
  -- the number of pieces
  have μt : μ ≤ m * t := by
    have h1 : toll (W * T) (a / 4) 0 = ((W * T) ^ (a / 4))⁻¹ := by
      rw [toll, max_eq_left zero_le_one, one_div, Real.inv_rpow (by linarith)]
    have h2 : (W * T) ^ (a / 4) = W ^ (a / 4) * t := by
      rw [Real.mul_rpow (by linarith) T0.le, ht]
    have h3 : 0 < (W * T) ^ (a / 4) := by positivity
    have h4 := j5.trans hw'
    rw [h1, ← div_eq_mul_inv, div_le_iff₀ h3, h2] at h4
    rw [hm, countFactor]
    linarith
  have loss : t ^ 2 * μ ≤ m * t ^ 3 := by
    calc t ^ 2 * μ ≤ t ^ 2 * (m * t) := by gcongr
      _ = _ := by ring
  have L1 : 3 / 4 * h ≤ L := by linarith
  have L0 : 0 < L := by linarith
  -- the speed on the long pieces
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (y:ℝ) - x - J := ⟨_, rfl⟩
  have Δ1 : |Δ| ≤ |(y:ℝ) - x| + m * t := by
    rw [hΔ]
    exact (abs_sub _ _).trans (by linarith)
  have mtq : m * t ≤ qs * (m * t ^ 3) / 4 := by
    have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ m * t by positivity)
    linarith
  have qL : Δ / L * L = Δ := div_mul_cancel₀ _ L0.ne'
  have qa : |Δ / L| = |Δ| / L := by rw [abs_div, abs_of_pos L0]
  have speed : |Δ / L| ≤ 3 / 4 * qs := by
    rw [qa, div_le_iff₀ L0]
    have h1 := mul_le_mul_of_nonneg_left (show h - m * t ^ 3 ≤ L by linarith) q0.le
    have h2 := mul_le_mul_of_nonneg_left hbig q0.le
    linarith
  have far : |Δ / L| * h ≤ 4 / 3 * |Δ| := by
    rw [qa, div_mul_eq_mul_div, div_le_iff₀ L0]
    have := mul_le_mul_of_nonneg_left L1 (abs_nonneg Δ)
    linarith
  have fits : |(x:ℝ) + 0| + |Δ / L| * h + μ + 1 ≤ R := by
    have h1 := abs_sub (y:ℝ) (x:ℝ)
    have h2 : B ≤ B ^ 2 := le_self_pow₀ B0 two_ne_zero
    have h3 : 0 ≤ (ρ - 1) * B ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [← hB] at hx hy hR
    rw [add_zero, hR]
    linarith
  obtain ⟨p, hp, cp⟩ := go x 0 (Δ / L) speed fits
  have ends : x + J + round (0 + Δ / L * L) = y := by
    rw [zero_add, qL, hΔ, show (y:ℝ) - x - J = ((y - x - J : ℤ):ℝ) by push_cast; ring,
      round_intCast]
    ring
  rw [ends, round_zero, add_zero] at hp
  refine ⟨p, hp, cp.trans ?_⟩
  -- the shape
  have s1 : L * costShape X lam 1 (Δ / L) = costShape X lam L Δ := (shape_scale X lam Δ L0).symm
  have s2 := (abs_le.1 (lip L h Δ ((y:ℝ) - x) L0.le h0.le)).2
  have s3 : |L - h| ≤ m * t ^ 3 := by rw [abs_le]; constructor <;> linarith
  have s4 : |Δ - ((y:ℝ) - x)| ≤ m * t ^ 3 := by
    rw [hΔ, show (y:ℝ) - x - J - (y - x) = -J by ring, abs_neg]
    refine (j1.trans μt).trans ?_
    calc m * t = m * t ^ 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by norm_num)) (by linarith)
  have s5 : costShape X lam L Δ ≤ costShape X lam h ((y:ℝ) - x) + 2 * Λ * (m * t ^ 3) := by
    have h1 : kappa X.speed lam * |L - h| ≤ Λ * (m * t ^ 3) := by gcongr
    have h2 : lam * |Δ - ((y:ℝ) - x)| ≤ Λ * (m * t ^ 3) := by gcongr
    linarith
  have s6 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ 1 + ε by linarith)
  have s7 : ε * (2 * Λ * (m * t ^ 3)) ≤ 1 * (2 * Λ * (m * t ^ 3)) := by gcongr
  -- the pieces
  have p1 : (10 * G * t ^ 2 + 2 * Λ + 2) * μ ≤ (10 * G + 2 * Λ + 2) * (m * t ^ 3) := by
    have h1 : 10 * G * t ^ 2 + 2 * Λ + 2 ≤ (10 * G + 2 * Λ + 2) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) t1) (show 0 ≤ 2 * Λ + 2 by linarith)
      linarith
    calc _ ≤ (10 * G + 2 * Λ + 2) * t ^ 2 * (m * t) := by gcongr
      _ = _ := by ring
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k := ⟨_, rfl⟩
  have ℓ1 : 1 ≤ ℓ := hℓ ▸ one_le_pow₀ (by linarith)
  have p2 : E ≤ pieceError t₀ a K C κ W k * 3 ^ k * (B * ℓ) := by
    have h4 := budget_triple (k := k) VT hρ
    rw [← hℓ] at h4
    rw [hE, ← hB]
    calc _ ≤ pieceError t₀ a K C κ W k * (B * (3 ^ k * ℓ)) := by gcongr
      _ = _ := by ring
  have w0 : 0 ≤ w := part.nonneg (by linarith)
  have p3 : E * toll (W * T) (a / 4) (W * T) * w ≤
      pieceError t₀ a K C κ W k * 3 ^ k * (B * ℓ) * totalCharge (a / 4) := by
    have h1 : toll (W * T) (a / 4) (W * T) = 1 := by
      rw [toll, max_eq_right T1, div_self (by linarith), Real.one_rpow]
    rw [h1, mul_one]
    gcongr
  have p4 : (10 * G + 6 * Λ + 2) * (m * t ^ 3) ≤ (10 * G + 6 * Λ + 2) * m * K₀ * (B * ℓ) := by
    have h1 : K₀ * B ≤ K₀ * (B * ℓ) := by
      gcongr
      exact le_mul_of_one_le_right (by linarith) ℓ1
    calc _ ≤ (10 * G + 6 * Λ + 2) * (m * (K₀ * (B * ℓ))) := by
          gcongr
          exact t3A.trans h1
      _ = _ := by ring
  rw [s1, ← hB, ← hℓ, ← hm, ← hK₀]
  linarith

end TetrominoDeposition.Mix.Shell
