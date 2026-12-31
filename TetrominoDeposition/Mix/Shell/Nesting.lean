/-
Le Chen. **L:mix-nesting**, E:mix-59, with constants common to all fractions. Every condition
of the upper bound says that a constant is at most a small power of n. The first size n₀ is
chosen after Z and the exponent of the two ends. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.NestedFar
public import TetrominoDeposition.Mix.Shell.NestedUpper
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
open Shells.Variables (span kappa totalCharge_ge)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ} {t₀ a K : ℝ}

/-- The growth holds with any smaller exponent. -/
lemma Grows.weaken (g : Grows A t₀ a K) {b : ℝ} (hb : 0 < b) (hba : b ≤ a) : Grows A t₀ b K :=
  ⟨g.first, hb, g.const, g.one, g.mono, fun s t hs hst => by
    have s0 : 0 < s := by linarith [g.first]
    have := g.one s hs
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      ((one_le_div s0).2 hst) hba) (by linarith)).trans (g.power s t hs hst)⟩

/-- A larger constant gives a weaker second line. -/
lemma FarLine.weaken {B c M M' γ W T r v : ℝ} {k : ℕ} {Y : AxisZ}
    (H : FarLine X B c M γ W T r v k Y) (hM : M ≤ M') (hv : 0 ≤ v) (hT : 0 < T) :
    FarLine X B c M' γ W T r v k Y := by
  intro o p hp hw a b ha hb ρ hfar
  refine le_trans (sub_le_sub_left ?_ _) (H o p hp hw a b ha hb (lt_of_le_of_lt ?_ hfar))
  · gcongr
  · gcongr

/-- A constant is at most a given power of n, from some size on. -/
lemma first_size (B : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ n₀ : ℝ, 2 ≤ n₀ ∧ ∀ n : ℝ, n₀ ≤ n → B ≤ n ^ e := by
  have b1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  refine ⟨max 2 (max B 1 ^ (1 / e)), le_max_left _ _, fun n hn => ?_⟩
  calc B ≤ max B 1 := le_max_left _ _
    _ = (max B 1 ^ (1 / e)) ^ e := by
      rw [← Real.rpow_mul b1.le, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]
    _ ≤ n ^ e := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hn) he.le

/-- The logarithm of a power of n is at most a multiple of any power of n. -/
lemma log_power {c j e n : ℝ} (hc : 0 < c) (hj : 0 < j) (he : 0 < e) (hn : 0 < n) :
    Real.log (c * n ^ j) ≤ c ^ (e / j) / (e / j) * n ^ e := by
  have h := Real.log_le_rpow_div (show 0 ≤ c * n ^ j by positivity) (show 0 < e / j by positivity)
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hn.le, mul_div_cancel₀ _ hj.ne'] at h
  exact h.trans_eq (by ring)

/-- The factor of the largest budget. -/
def topFactor (κ W Z P E : ℝ) : ℝ :=
  budgetFactor κ W * (Z * W ^ κ + 14 ^ (P * κ / E) / (P * κ / E)) * (W ^ 2) ^ κ

/-- The largest budget of a piece is a small power of n. -/
lemma top_bound {κ W Z P E n r T ρ : ℝ} (hκ : 0 < κ) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hP : 0 < P)
    (hE : 0 < E) (hn : 1 ≤ n) (hr : 1 ≤ r) (hr' : r ≤ n ^ P) (hT : 1 ≤ T) (hT' : T ≤ W * n ^ P)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 1 + n ^ E) :
    topBudget κ W Z r T (6 * ρ) ≤ topFactor κ W Z P E * (n ^ (P * κ) * n ^ (P * κ)) := by
  have n0 : 0 < n := by linarith
  have B1 := budgetFactor_ge hκ hW
  have nE : 1 ≤ n ^ E := Real.one_le_rpow hn hE.le
  have nP : 0 < n ^ P := by positivity
  have e1 : (n ^ P) ^ κ = n ^ (P * κ) := (Real.rpow_mul n0.le _ _).symm
  have h1 : shellAllowance κ Z r T ≤ Z * W ^ κ * n ^ (P * κ) := by
    have m : max (T / r) (r / T) ≤ W * n ^ P := by
      refine max_le ((div_le_self (by linarith) hr).trans hT') ?_
      exact (div_le_self (by linarith) hT).trans (hr'.trans (le_mul_of_one_le_left nP.le hW))
    calc Z * max (T / r) (r / T) ^ κ ≤ Z * (W * n ^ P) ^ κ := by gcongr
      _ = _ := by rw [Real.mul_rpow (by linarith) nP.le, e1]; ring
  have h2 : Real.log (2 + 6 * ρ) ≤ 14 ^ (P * κ / E) / (P * κ / E) * n ^ (P * κ) :=
    (Real.log_le_log (by linarith) (by linarith : 2 + 6 * ρ ≤ 14 * n ^ E)).trans
      (log_power (by norm_num) hE (by positivity) n0)
  have h3 : (W * T) ^ κ ≤ (W ^ 2) ^ κ * n ^ (P * κ) := by
    rw [← e1, ← Real.mul_rpow (by positivity) nP.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hκ.le
    calc W * T ≤ W * (W * n ^ P) := by gcongr
      _ = _ := by ring
  have l6 : 0 ≤ Real.log (2 + 6 * ρ) := Real.log_nonneg (by linarith)
  have v0 := allowance_ge hκ hZ (by linarith : 0 < r) (by linarith : 0 < T)
  unfold topBudget topFactor
  calc _ ≤ budgetFactor κ W * (Z * W ^ κ * n ^ (P * κ) +
        14 ^ (P * κ / E) / (P * κ / E) * n ^ (P * κ)) * ((W ^ 2) ^ κ * n ^ (P * κ)) := by gcongr
    _ = _ := by ring

/-- The slope lam is bounded, and so is the gain of speed at lam. Φ is Lipschitz with these
constants. -/
theorem uniform_slope (hs : UniformScale.{v}) (hl : UniformSupportLines.{v}) :
    ∃ Λ t₁ : ℝ, 1 ≤ Λ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (rs B lam : ℝ),
      t₁ ≤ rs → IsScale X rs B → Supports X (B ^ 2 / rs) lam →
        0 ≤ lam ∧ lam ≤ Λ ∧ kappa X.speed lam ≤ Λ ∧ ∀ h s x y : ℝ, 0 ≤ h → 0 ≤ s →
          |costShape X lam h x - costShape X lam s y| ≤
            kappa X.speed lam * |h - s| + lam * |x - y| := by
  obtain ⟨_, _, s₀, _, _, hs₀, hs⟩ := hs
  obtain ⟨_, C, t₁, _, _, hC, _, -, hl⟩ := hl
  refine ⟨C, max t₁ s₀, hC, fun S _ X rs B lam h1 hB hlam => ?_⟩
  have r2 : s₀ ≤ rs := (le_max_right _ _).trans h1
  have rs0 : 0 < rs := by linarith
  obtain ⟨⟨l0, l1⟩, shape, -, -, pos, -, lip, -⟩ :=
    hl S X rs B lam ((le_max_left _ _).trans h1) hB hlam
  have B1 := hB.1
  have l2 : lam ≤ C := l1.trans (div_le_self (by linarith) B1)
  have Q0 : 0 ≤ B ^ 2 / rs := by positivity
  have Q1 : B ^ 2 / rs ≤ 1 := by
    rw [div_le_one rs0]
    have := pow_le_pow_left₀ (by linarith) ((hs S X rs r2).2 _ hB).2 2
    rwa [Real.sq_sqrt rs0.le] at this
  refine ⟨l0.le, l2, ?_, lip⟩
  have h2 := (shape 1 (B ^ 2 / rs) one_pos (by rw [mul_one, abs_of_nonneg Q0])).2
  have h3 := pos 1 (B ^ 2 / rs) zero_le_one
  rw [h2, one_mul, div_one] at h3
  have h4 : lam * (B ^ 2 / rs) - kappa X.speed lam = Shells.Dual.phi X.speed (B ^ 2 / rs) := hlam
  have h5 := mul_le_mul_of_nonneg_left Q1 l0.le
  linarith

/-- **L:mix-nesting** from the ratios and E:mix-54. -/
theorem nestingSupply : NestingSupply.{v} := by
  intro hs hr hl
  obtain ⟨a₁, t₁, ha₁, ht₁, two⟩ := uniform_lower_far hs hr hl
  obtain ⟨a₂, ha₂, grow⟩ := uniform_grows hr
  obtain ⟨Λ, t₂, hΛ, slope⟩ := uniform_slope hs hl
  obtain ⟨_, _, s₀, _, _, hs₀, hs⟩ := hs
  obtain ⟨a, ea⟩ : ∃ a, a = min a₂ 1 := ⟨_, rfl⟩
  have ha : 0 < a := ea ▸ lt_min ha₂ one_pos
  have ha' : a ≤ 1 := ea ▸ min_le_right _ _
  have ha₂' : a ≤ a₂ := ea ▸ min_le_left _ _
  refine ⟨a₁ / 4, max t₁ t₂, by positivity, ht₁.trans (le_max_left _ _), ?_⟩
  intro t₀ ε rs C G k h0 h1 h2 h3 h4 hC hG hk ξ P hξ hP
  have P0 : 0 < P := hξ.trans hP
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨min (a₁ / (2 * k)) (ξ * a / (16 * P * k)), by positivity, ?_⟩
  intro κ W hκ hκ₀ hW
  have k1 : κ * k ≤ a₁ / 2 := by
    have := hκ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨e, he⟩ : ∃ e, e = ξ * a / 8 := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ by positivity
  have k2 : 2 * (P * κ) * k ≤ e := by
    have := hκ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [he]
    linarith
  have k3 : κ * k ≤ a / 2 := by
    refine le_of_mul_le_mul_left ?_ hξ
    have := mul_le_mul_of_nonneg_right hP.le (show 0 ≤ κ * k by positivity)
    have := mul_pos hξ ha
    linarith
  obtain ⟨M₁, c, hM₁, hc, two⟩ := two t₀ ε rs C k h0 h1 h2 h3 ((le_max_left _ _).trans h4) hC
    κ W hκ k1 hW
  obtain ⟨K, hK, grow⟩ := grow t₀ h0
  have ch := totalCharge_ge (show 0 < a / 4 by positivity)
  have B1 := budgetFactor_ge hκ hW
  have m0 : 0 ≤ countFactor a W := by unfold countFactor; positivity
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = pieceError t₀ a K C κ W k * 3 ^ k *
      Shells.Variables.totalCharge (a / 4) +
      (10 * G + 6 * Λ + 2) * countFactor a W * (K * t₀ ^ a) := ⟨_, rfl⟩
  have M₂0 : 0 ≤ M₂ := by
    rw [hM₂]
    unfold pieceError
    positivity
  refine ⟨M₁ + M₂, c, by linarith, hc, ?_⟩
  intro Z E hZ hE
  have E0 : 0 < E := by linarith
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = topFactor κ W Z P E := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃⟩ : ∃ D₃, D₃ = (3 * W ^ 2) ^ (e / P) / (e / P) := ⟨_, rfl⟩
  obtain ⟨D₄, hD₄⟩ : ∃ D₄, D₄ = (13 * W) ^ (e / (P + E)) / (e / (P + E)) := ⟨_, rfl⟩
  have d2 : 0 ≤ D₂ := by rw [hD₂]; unfold topFactor; positivity
  have d3 : 0 ≤ D₃ := hD₃ ▸ by positivity
  have d4 : 0 ≤ D₄ := hD₄ ▸ by positivity
  have b2 : 0 ≤ 4 * countFactor a W * W := by positivity
  have b3 : 0 ≤ countFactor a W * (K * t₀ ^ a) := by positivity
  have b4 : 0 ≤ C * D₂ ^ k := by positivity
  have rs0 : 0 < rs := by linarith
  obtain ⟨n₀, hn₀, size⟩ := first_size (1 + t₀ + s₀ + 4 * rs + 4 * countFactor a W * W +
    countFactor a W * (K * t₀ ^ a) + C * D₂ ^ k + D₃ + D₄) e0
  refine ⟨n₀, hn₀, ?_⟩
  intro S _ X A hA qs lam hlam Y hY _ n r T hn hr1 hr2 hT1 hT2 H
  have n1 : 1 ≤ n := by linarith
  have n0 : 0 < n := by linarith
  have big := size n hn
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n ^ e := ⟨_, rfl⟩
  rw [← hν] at big
  have r1 : 1 ≤ r := (Real.one_le_rpow n1 hξ.le).trans hr1
  have T1 : 1 ≤ T := (Real.one_le_rpow n1 (by positivity)).trans hT1
  have T0 : 0 < T := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = T ^ (a / 4) := ⟨_, rfl⟩
  have νt : ν ≤ t := by
    rw [hν, ht, he, show ξ * a / 8 = ξ / 2 * (a / 4) by ring, Real.rpow_mul n0.le]
    exact Real.rpow_le_rpow (by positivity) hT1 (by positivity)
  have tT : t ≤ T := by
    rw [ht]
    exact (Real.rpow_le_rpow_of_exponent_le T1 (by linarith)).trans_eq (Real.rpow_one T)
  have t4 : t ^ 4 ≤ T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul T0.le]
    refine (Real.rpow_le_rpow_of_exponent_le T1 ?_).trans_eq (Real.rpow_one T)
    norm_num
    linarith
  have t1 : 1 ≤ t := by linarith
  have ν1 : 1 ≤ ν := by linarith
  have hT : t₀ ≤ T := by linarith
  have νν : ν * ν ≤ t ^ 2 := by
    rw [pow_two]
    gcongr
  have small {D : ℝ} (hD : D ≤ ν) : D * ν ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right hD (by linarith)).trans νν
  have hB := hA rs h3
  obtain ⟨l0, l1, l2, lip⟩ := slope S X rs (A rs) lam ((le_max_right _ _).trans h4) hB hlam
  have g := (grow S X A hA).weaken ha ha₂'
  have AT := g.one T hT
  have root : A T ^ 2 ≤ T := by
    have := pow_le_pow_left₀ (by linarith) ((hs S X T (by linarith)).2 _ (hA T hT)).2 2
    rwa [Real.sq_sqrt T0.le] at this
  have q0 : 1 / rs ≤ qs := div_le_div_of_nonneg_right (one_le_pow₀ hB.1) rs0.le
  have q1 : 0 < qs := lt_of_lt_of_le (by positivity) q0
  have v1 := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have nP : 1 ≤ n ^ P := Real.one_le_rpow n1 P0.le
  have nE : 1 ≤ n ^ E := Real.one_le_rpow n1 E0.le
  have c1 : 4 ≤ qs * t ^ 2 := by
    calc 4 = 1 / rs * (4 * rs) := by field_simp
      _ ≤ qs * t ^ 2 := by
        gcongr
        exact le_trans (by linarith) (le_self_pow₀ t1 two_ne_zero)
  have c5 : Real.log (2 + W * max T r) ≤ t ^ 2 := by
    have h5 : max T r ≤ W * n ^ P :=
      max_le hT2 (hr2.trans (le_mul_of_one_le_left (by linarith) hW))
    have h6 : 1 ≤ W ^ 2 * n ^ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW) nP
    have h7 : 2 + W * max T r ≤ 3 * W ^ 2 * n ^ P := by
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ W by linarith)
      linarith
    refine (Real.log_le_log (by positivity) h7).trans
      ((log_power (by positivity) P0 e0 n0).trans ?_)
    rw [← hD₃, ← hν]
    exact small (by linarith)
  obtain ⟨low, far⟩ := two S X A hA lam hlam Y hY G Z r T hZ r1 hT H
  have low' := low.weaken (show M₁ ≤ M₁ + M₂ by linarith) (by linarith) (by linarith) T0
  have far' := far.weaken (show M₁ ≤ M₁ + M₂ by linarith) (by linarith) T0
  refine ⟨low', far', ?_⟩
  intro o b d hb hd hw h hh x y hx hy hxy ρ
  have A2 : 1 ≤ A T ^ 2 := one_le_pow₀ AT
  have mx : 0 ≤ max |(x:ℝ)| |(y:ℝ)| := le_max_of_le_left (abs_nonneg _)
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity)
  have eρ : (ρ - 1) * A T ^ 2 = max |(x:ℝ)| |(y:ℝ)| := by
    change (1 + max |(x:ℝ)| |(y:ℝ)| / A T ^ 2 - 1) * A T ^ 2 = _
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  have mN : max |(x:ℝ)| |(y:ℝ)| ≤ n ^ E := max_le hx hy
  have hρ' : ρ ≤ 1 + n ^ E := add_le_add_right ((div_le_self mx A2).trans mN) 1
  have c4 : C * topBudget κ W Z r T (6 * ρ) ^ k ≤ t ^ 2 := by
    have h5 := top_bound hκ hW hZ P0 E0 n1 r1 hr2 T1 hT2 hρ hρ'
    rw [← hD₂] at h5
    have h6 : 0 ≤ topBudget κ W Z r T (6 * ρ) := by
      have : 0 ≤ Real.log (2 + 6 * ρ) := Real.log_nonneg (by linarith)
      unfold topBudget
      positivity
    have h7 : (n ^ (P * κ) * n ^ (P * κ)) ^ k ≤ ν := by
      rw [← Real.rpow_add n0, ← Real.rpow_natCast, ← Real.rpow_mul n0.le, hν]
      exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
    calc C * topBudget κ W Z r T (6 * ρ) ^ k
        ≤ C * (D₂ * (n ^ (P * κ) * n ^ (P * κ))) ^ k := by gcongr
      _ = C * D₂ ^ k * (n ^ (P * κ) * n ^ (P * κ)) ^ k := by rw [mul_pow]; ring
      _ ≤ C * D₂ ^ k * ν := by gcongr
      _ ≤ _ := small (by linarith)
  have c6 : Real.log (2 + (6 * ρ - 1) * A T ^ 2) ≤ t ^ 2 := by
    have h5 : (6 * ρ - 1) * A T ^ 2 = 5 * A T ^ 2 + 6 * max |(x:ℝ)| |(y:ℝ)| := by
      rw [← eρ]
      ring
    have h6 : 2 + (5 * A T ^ 2 + 6 * max |(x:ℝ)| |(y:ℝ)|) ≤ 13 * W * n ^ (P + E) := by
      rw [Real.rpow_add n0]
      have i1 : W * n ^ P ≤ W * (n ^ P * n ^ E) := by
        gcongr
        exact le_mul_of_one_le_right (by linarith) nE
      have i2 : n ^ E ≤ W * (n ^ P * n ^ E) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hW nP)
      linarith
    rw [h5]
    refine (Real.log_le_log (by positivity) h6).trans
      ((log_power (by positivity) (by linarith) e0 n0).trans ?_)
    rw [← hD₄, ← hν]
    exact small (by linarith)
  obtain ⟨p, hp, cp⟩ := nested_upper hY (scale_slow h0 hA) g l0 l1 l2 lip h1.le (by linarith) hC hG
    hk hκ k3 hW hZ r1 hT H hρ q1 ht t1 t4 c1 (by linarith) (by linarith) c4 c5 c6 o b d hb hd hw hh
    x y (eρ ▸ le_max_left _ _) (eρ ▸ le_max_right _ _) hxy
  refine ⟨p, hp, cp.trans (add_le_add_right ?_ _)⟩
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  rw [← hM₂]
  gcongr
  linarith

end TetrominoDeposition.Mix.Shell
