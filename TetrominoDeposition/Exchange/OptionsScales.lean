/-
Le Chen. The powers of n used in L:tt-options. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CommonTransfer
public import TetrominoDeposition.Shells.Variables.Frequency

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Shells.Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ}

lemma nat_power {e : ℝ} (he : 0 < e) : Tendsto (fun n : ℕ => (n:ℝ)^e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

/-- The cost scale is at least a power of time. -/
lemma cost_low (hS : S.Physical v) : ∃ k : ℝ, 0 < k ∧ ∀ t, S.t₀ ≤ t → k * t^S.a ≤ S.B t := by
  have h0 : 0 < S.t₀ := zero_lt_one.trans_le hS.t₀_ge
  have hR : 0 < S.R := zero_lt_one.trans_le hS.R_ge
  have hB := hS.pos _ h0
  refine ⟨S.B S.t₀/(S.R*S.t₀^S.a),by positivity,fun t ht => ?_⟩
  have h := (hS.ratios _ _ le_rfl ht).1
  rw [le_div_iff₀ hB,Real.div_rpow (h0.le.trans ht) h0.le] at h
  refine le_trans (le_of_eq ?_) h
  have : 0 < S.t₀^S.a := by positivity
  field_simp

/-- Powers of the logarithm are below the cost scale at any power of n. -/
lemma cost_big (hS : S.Physical v) (b K : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    ∀ t : ℝ, (n:ℝ)^e ≤ t → K * Real.log (2+n)^b + K ≤ S.B t := by
  obtain ⟨k,hk,h⟩ := cost_low hS
  have ha := hS.a_pos
  have h2 : 0 < e*S.a/2 := by positivity
  obtain ⟨C,hC,hl⟩ := log_power b h2
  filter_upwards [hl,(nat_power he).eventually_ge_atTop S.t₀,eventually_ge_atTop 1,
    (nat_power h2).eventually_ge_atTop (|K| * (C+1)/k)] with n h3 h4 h5 h6 t ht
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h5
  have hn0 : (0:ℝ) < n := by linarith
  refine le_trans ?_ (h t (h4.trans ht))
  have h7 : (n:ℝ)^(e*S.a/2) * (n:ℝ)^(e*S.a/2) ≤ t^S.a := by
    rw [← Real.rpow_add hn0,add_halves,Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow (by positivity) ht ha.le
  have h8 : (1:ℝ) ≤ (n:ℝ)^(e*S.a/2) := Real.one_le_rpow hn h2.le
  have h9 : 0 ≤ Real.log (2+n)^b := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  rw [div_le_iff₀ hk] at h6
  calc K * Real.log (2+n)^b + K ≤ |K| * (C * (n:ℝ)^(e*S.a/2)) + |K| * (n:ℝ)^(e*S.a/2) := by
        have a1 : K * Real.log (2+n)^b ≤ |K| * (C * (n:ℝ)^(e*S.a/2)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K) h9).trans
            (mul_le_mul_of_nonneg_left h3 (abs_nonneg K))
        have a2 : K ≤ |K| * (n:ℝ)^(e*S.a/2) :=
          (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) h8)
        linarith
    _ = |K| * (C+1) * (n:ℝ)^(e*S.a/2) := by ring
    _ ≤ (n:ℝ)^(e*S.a/2)*k * (n:ℝ)^(e*S.a/2) := by gcongr
    _ = k * ((n:ℝ)^(e*S.a/2) * (n:ℝ)^(e*S.a/2)) := by ring
    _ ≤ k * t^S.a := by gcongr

lemma width_mono (hS : S.Physical v) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : S.W s ≤ S.W t :=
  pow_le_pow_left₀ (hS.pos s hs).le (hS.mono hs (hs.trans_le h) h) 2

lemma width_ratio (hS : S.Physical v) {s t : ℝ} (hs : S.t₀ ≤ s) (h : s ≤ t) :
    S.W t ≤ t/s * S.W s := by
  have h0 : 0 < s := zero_lt_one.trans_le (hS.t₀_ge.trans hs)
  have hB := hS.pos s h0
  have h1 := (hS.ratios s t hs h).2.2
  rw [div_le_iff₀ hB] at h1
  have h2 := pow_le_pow_left₀ (hS.pos t (h0.trans_le h)).le h1 2
  rwa [mul_pow,Real.sq_sqrt (div_pos (h0.trans_le h) h0).le] at h2

/-- The sites of an allowed list are below the square of n. -/
lemma sites_room (hS : S.Physical v) {g : ℝ} (hg : g ≤ 1/2) : ∀ᶠ n : ℕ in atTop,
    4 * (n:ℝ)^g * S.W n ≤ (n:ℝ)^(2:ℝ) := by
  have h0 : 0 < S.t₀ := zero_lt_one.trans_le hS.t₀_ge
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop S.t₀,eventually_ge_atTop 1,
    (nat_power (show (0:ℝ) < 1/2 by norm_num)).eventually_ge_atTop (4*(S.W S.t₀/S.t₀))]
    with n h1 h2 h3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0:ℝ) < n := by linarith
  have h4 := width_ratio hS le_rfl h1
  have h5 : (n:ℝ)^g ≤ (n:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hn hg
  have hW : 0 ≤ S.W S.t₀ := sq_nonneg _
  have h6 : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
    rw [← Real.rpow_add hn0]; norm_num
  calc 4 * (n:ℝ)^g * S.W n ≤ 4 * (n:ℝ)^(1/2:ℝ) * (n/S.t₀*S.W S.t₀) := by
        gcongr
        exact sq_nonneg _
    _ = (4*(S.W S.t₀/S.t₀)) * (n:ℝ)^(1/2:ℝ) * n := by ring
    _ ≤ (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/2:ℝ) * n := by gcongr
    _ = (n:ℝ)^(2:ℝ) := by rw [h6,Real.rpow_two]; ring

/-- The radius of the diameter bound on the whole horizon is a small part of
the space unit at the least radius. -/
lemma near_room (hS : S.Physical v) {c₁ ρ ζ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/4)
    (hρ2 : ρ ≤ c₁/3) (hζ : 0 < ζ) (hζρ : ζ ≤ ρ) (hc1 : c ≤ c₁/4) (hc2 : c ≤ S.a/2) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)^(1+ζ))^(-c₁) * S.W ((n:ℝ)^(1+ζ)) + 3 ≤
      (n:ℝ)^(-c) * S.W ((n:ℝ)^(1-ρ/2)) := by
  have ha := hS.a_pos
  have hc₁ : 0 < c₁ := by linarith
  obtain ⟨k,hk,hlow⟩ := cost_low hS
  have he : 0 < 1-ρ/2 := by linarith
  filter_upwards [(nat_power he).eventually_ge_atTop S.t₀,eventually_ge_atTop 1,
    (nat_power (show 0 < c₁/4 by positivity)).eventually_ge_atTop 2,
    (nat_power ha).eventually_ge_atTop (6/k^2)] with n h1 h2 h3 h4
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0:ℝ) < n := by linarith
  set w := S.W ((n:ℝ)^(1-ρ/2)) with hw
  have hw0 : 0 ≤ w := sq_nonneg _
  have hle : (n:ℝ)^(1-ρ/2) ≤ (n:ℝ)^(1+ζ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h5 := width_ratio hS h1 hle
  rw [← Real.rpow_sub hn0] at h5
  -- the first term
  have h6 : ((n:ℝ)^(1+ζ))^(-c₁) * S.W ((n:ℝ)^(1+ζ)) ≤ (n:ℝ)^(-c)/2 * w := by
    have h7 : ((n:ℝ)^(1+ζ))^(-c₁) * (n:ℝ)^(1+ζ-(1-ρ/2)) ≤ (n:ℝ)^(-(c₁/4)) * (n:ℝ)^(-c) := by
      rw [← Real.rpow_mul hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hn ?_
      nlinarith
    have h8 : (n:ℝ)^(-(c₁/4)) ≤ 1/2 := by
      rw [Real.rpow_neg hn0.le,inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos h3
    calc _ ≤ ((n:ℝ)^(1+ζ))^(-c₁) * ((n:ℝ)^(1+ζ-(1-ρ/2)) * w) := by gcongr
      _ = (((n:ℝ)^(1+ζ))^(-c₁) * (n:ℝ)^(1+ζ-(1-ρ/2))) * w := by ring
      _ ≤ ((n:ℝ)^(-(c₁/4)) * (n:ℝ)^(-c)) * w := by gcongr
      _ ≤ (1/2 * (n:ℝ)^(-c)) * w := by gcongr
      _ = _ := by ring
  -- the constant
  have h9 : 3 ≤ (n:ℝ)^(-c)/2 * w := by
    have h10 := pow_le_pow_left₀ (by positivity) (hlow _ h1) 2
    have h11 : (n:ℝ)^S.a ≤ (n:ℝ)^(-c) * (((n:ℝ)^(1-ρ/2))^S.a)^2 := by
      rw [← Real.rpow_mul hn0.le,← Real.rpow_natCast,← Real.rpow_mul hn0.le,
        ← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hn ?_
      push_cast
      nlinarith
    rw [div_le_iff₀ (by positivity)] at h4
    have h12 : k^2 * (n:ℝ)^S.a ≤ (n:ℝ)^(-c) * w := by
      calc _ ≤ k^2 * ((n:ℝ)^(-c) * (((n:ℝ)^(1-ρ/2))^S.a)^2) := by gcongr
        _ = (n:ℝ)^(-c) * (k*((n:ℝ)^(1-ρ/2))^S.a)^2 := by ring
        _ ≤ _ := by gcongr; exact h10
    linarith
  linarith

/-- The dyadic radii lie between the two powers. -/
lemma radius_range {d e n : ℝ} (he : 0 ≤ e) (hn : 1 ≤ n) {j : ℕ}
    (hj : j ∈ Variables.indices d e n) :
    n^d ≤ Variables.radius j ∧ Variables.radius j ≤ n^e := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
  have h0 : 0 < n := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr : Variables.radius j = Real.exp (j*Real.log 2) := by
    rw [Variables.radius,← Real.rpow_natCast,Real.rpow_def_of_pos two_pos,mul_comm]
  rw [hr,Real.rpow_def_of_pos h0,Real.rpow_def_of_pos h0]
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr h1)
    rw [div_le_iff₀ hl] at this
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have h3 : 0 ≤ e*Real.log n/Real.log 2 := by
      have := Real.log_nonneg hn
      positivity
    have := (Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp h2)).trans (Nat.floor_le h3)
    rw [le_div_iff₀ hl] at this
    linarith

end TetrominoDeposition.Exchange
