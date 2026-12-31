/-
Le Chen. The errors of P:tt-cost at a small multiple of the duration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ForceRange
public import TetrominoDeposition.Shells.Interior.ExitScale
public import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.GainSmall

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison allowance)
open Intervals ForceRange

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ : ℝ}

/-- The error at durations up to τT. -/
lemma small (f : S.Physical v) {C u r : ℝ} (hC : 1 ≤ C) (hu : 1 ≤ u) (hr : 0 ≤ r) (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ T h : ℝ, 0 < τ → τ ≤ 1 → S.t₀ ≤ τ*T → h ≤ τ*T →
      C * S.errB h * (far u r * (1 + Real.log (2 + T / max 1 h)))^k ≤
        K * τ^(S.a/2) * S.B T := by
  obtain ⟨E₀,hE₀,hb⟩ := budget f k
  obtain ⟨E₁,hE₁,hl⟩ := log_power (half_pos f.a_pos) zero_le_one k
  have hL := far_one hu hr
  refine ⟨C * far u r^k * E₀ * E₁ * S.R,?_,?_⟩
  · have h1 : 1 ≤ far u r^k := one_le_pow₀ hL
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC h1) hE₀) hE₁) f.R_ge
  intro τ T h hτ hτ1 hT hh
  have hm0 : 0 < τ*T := f.t₀_pos.trans_le hT
  have hT0 : 0 < T := pos_of_mul_pos_right hm0 hτ.le
  have hB := f.pos _ hm0
  have he := f.errB_pos h
  have hx : 1 ≤ 1/τ := (one_le_div hτ).mpr hτ1
  have hx0 : 0 < 1/τ := by positivity
  have h1 : 0 < max 1 h := lt_max_of_lt_left one_pos
  have hq : 0 ≤ τ*T / max 1 h := by positivity
  have l1 := log_nonneg hq
  have l2 := log_nonneg (show 0 ≤ 1*(1/τ) by positivity)
  have h2 : 1 + Real.log (2 + T / max 1 h) ≤
      (1 + Real.log (2 + 1*(1/τ))) * (1 + Real.log (2 + τ*T / max 1 h)) := by
    have h3 : 2 + T / max 1 h ≤ (2 + 1*(1/τ)) * (2 + τ*T / max 1 h) := by
      have h4 : T / max 1 h = 1/τ * (τ*T / max 1 h) := by field_simp
      rw [h4]
      nlinarith [mul_nonneg hx0.le hq]
    have h5 := Real.log_le_log (show 0 < 2 + T / max 1 h by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity)] at h5
    nlinarith [mul_nonneg l2 l1]
  have h6 := log_nonneg (show 0 ≤ T / max 1 h by positivity)
  have h7 : (1/τ)^(S.a/2) * S.B (τ*T) ≤ S.R * (τ^(S.a/2) * S.B T) := by
    have h8 := f.lowerRatio hT (mul_le_of_le_one_left hT0.le hτ1)
    rw [show T/(τ*T) = 1/τ by field_simp] at h8
    have h9 : (1/τ)^S.a = (1/τ)^(S.a/2) * (1/τ)^(S.a/2) := by
      rw [← Real.rpow_add hx0,add_halves]
    have h10 : τ^(S.a/2) * (1/τ)^(S.a/2) = 1 := by
      rw [← Real.mul_rpow hτ.le hx0.le,mul_one_div_cancel hτ.ne',Real.one_rpow]
    have hp : 0 ≤ τ^(S.a/2) := Real.rpow_nonneg hτ.le _
    calc (1/τ)^(S.a/2) * S.B (τ*T)
        = τ^(S.a/2) * ((1/τ)^S.a * S.B (τ*T)) := by
          rw [h9]
          linear_combination (-((1/τ)^(S.a/2) * S.B (τ*T))) * h10
      _ ≤ τ^(S.a/2) * (S.R * S.B T) := mul_le_mul_of_nonneg_left h8 hp
      _ = _ := by ring
  have hfar : 0 ≤ far u r := zero_le_one.trans hL
  calc C * S.errB h * (far u r * (1 + Real.log (2 + T / max 1 h)))^k
      ≤ C * S.errB h * (far u r * ((1 + Real.log (2 + 1*(1/τ))) *
          (1 + Real.log (2 + τ*T / max 1 h))))^k := by gcongr
    _ = C * far u r^k * (1 + Real.log (2 + 1*(1/τ)))^k *
          (S.errB h * (1 + Real.log (2 + τ*T / max 1 h))^k) := by
        rw [mul_pow,mul_pow]; ring
    _ ≤ C * far u r^k * (E₁ * (1/τ)^(S.a/2)) * (E₀ * S.B (τ*T)) := by
        have h0 : 0 ≤ C * far u r^k := mul_nonneg (zero_le_one.trans hC) (pow_nonneg hfar _)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hl _ hx) h0) (hb _ _ hT hh)
          (mul_nonneg he.le (pow_nonneg (by linarith) _)) (mul_nonneg h0 (by positivity))
    _ = C * far u r^k * E₀ * E₁ * ((1/τ)^(S.a/2) * S.B (τ*T)) := by ring
    _ ≤ C * far u r^k * E₀ * E₁ * (S.R * (τ^(S.a/2) * S.B T)) := by gcongr
    _ = _ := by ring

lemma allowed (f : S.Physical v) {T u r h : ℝ} {y i j : ℤ} (hu : 1 ≤ u) (hr : 0 ≤ r)
    (hT : S.t₀ ≤ T) (near : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ r * S.W T) :
    0 ≤ allowance S T y u h i j ∧
      allowance S T y u h i j ≤ far u r * (1 + Real.log (2 + T / max 1 h)) := by
  have hT0 := f.t₀_pos.trans_le hT
  have hW : 0 < S.W T := f.W_pos hT0
  have hw : S.errW T = S.W T := by rw [Scales.errW,max_eq_right hT]
  have hm0 : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y| := le_min (abs_nonneg _) (abs_nonneg _)
  have hl := log_nonneg (div_nonneg hT0.le (zero_le_one.trans (le_max_left 1 h)))
  have hL := far_one hu hr
  unfold allowance
  rw [hw]
  refine ⟨by linarith [log_nonneg (div_nonneg hm0 hW.le)],?_⟩
  have h3 : Real.log (2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T) ≤ Real.log (2+r) :=
    Real.log_le_log (by positivity) (by linarith [(div_le_iff₀ hW).mpr near])
  have h4 := le_mul_of_one_le_left hl hL
  have h5 : far u r = u + Real.log (2+r) := rfl
  linarith

/-- Short pieces gain little and nearby sites are connected at a small cost. -/
theorem costs (f : S.Physical v) (g : F.Valid S v B₀) {ε C u r : ℝ}
    (hε' : ε ≤ 1/2) (hC : 1 ≤ C) (hu : 1 ≤ u) (hr : 0 ≤ r) (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ᶠ T : ℝ in atTop,
      S.t₀ ≤ τ*T/2 ∧ 1 ≤ S.B (τ*T/2) ∧ ∀ (a : ℝ) (y : ℤ) (X : AxisZ),
        CostComparison S (v 0) F ε C k a T y u X →
        (∀ p : History, p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
          p.duration ≤ τ*T → min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ r * S.W T →
          -(K * τ^(S.a/2) * S.B T) - 2 ≤ p.cost (v 0)) ∧
        (∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T →
          τ*T/2 ≤ time d - time c → time d - time c ≤ τ*T →
          ∀ i j : ℤ, |(j:ℝ)-i| ≤ 2*S.W (τ*T/2) → min |(i:ℝ)-y| |(j:ℝ)-y| ≤ r * S.W T →
            ∃ p, Endpoints X none c d i j p ∧ p.cost (v 0) ≤ K * τ^(S.a/2) * S.B T) := by
  obtain ⟨K,hK,hsm⟩ := small f hC hu hr k
  have hFC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have hL := far_one hu hr
  refine ⟨(2*F.C*3^F.m+1)*K,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hK
  intro τ hτ hτ1
  have lim : Tendsto (fun T : ℝ => τ*T/2) atTop atTop :=
    (tendsto_id.const_mul_atTop hτ).atTop_div_const two_pos
  let Q := far u r * (1 + Real.log (2 + 2/τ))
  obtain ⟨h₀,hpoly⟩ := eventually_atTop.mp g.polynomial
  filter_upwards [lim.eventually_ge_atTop S.t₀,
    (f.grow.comp lim).eventually_ge_atTop 1,
    lim.eventually_ge_atTop (C*Q^k),lim.eventually_ge_atTop h₀,
    lim.eventually (Interior.exit_cone f one_pos g.q_pos one_pos)]
    with T hT hB1 hQ hh₀ cone
  refine ⟨hT,hB1,fun a y X cost => ?_⟩
  have hg0 : 0 < τ*T/2 := f.t₀_pos.trans_le hT
  have hτT : S.t₀ ≤ τ*T := by linarith
  have hT0 : 0 < T := pos_of_mul_pos_right (f.t₀_pos.trans_le hτT) hτ.le
  have hTt : S.t₀ ≤ T := hτT.trans (mul_le_of_le_one_left hT0.le hτ1)
  have hBT := f.pos T hT0
  have hpow : 0 < τ^(S.a/2) := Real.rpow_pos_of_pos hτ _
  have hKK : K * τ^(S.a/2) * S.B T ≤ (2*F.C*3^F.m+1)*K * τ^(S.a/2) * S.B T := by
    have : 0 ≤ 2*F.C*3^F.m * (K * τ^(S.a/2) * S.B T) := by positivity
    linarith
  constructor
  · intro p hp ha hb hd near
    rcases (time_mono_of hp).eq_or_lt with he | hlt
    · have h1 := (abs_le.mp (Variables.instant hp he (v 0)).2).1
      have : 0 ≤ (2*F.C*3^F.m+1)*K * τ^(S.a/2) * S.B T := by positivity
      linarith
    have h := (cost p.first p.last hp.1 hp.2.1 ha hb hlt p.start p.finish).1 p
      ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    obtain ⟨h1,h2⟩ := allowed f (h := p.duration) hu hr hTt near
    have h3 := hsm τ T p.duration hτ hτ1 hτT hd
    have h4 := g.nonneg p.duration ((p.finish:ℝ)-p.start) (sub_nonneg.mpr hlt.le)
    have h5 : C * S.errB p.duration * allowance S T y u p.duration p.start p.finish^k ≤
        C * S.errB p.duration * (far u r * (1 + Real.log (2 + T / max 1 p.duration)))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 k)
        (mul_nonneg (zero_le_one.trans hC) (f.errB_pos _).le)
    change (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - C * S.errB p.duration *
      allowance S T y u p.duration p.start p.finish^k ≤ _ at h
    have h6 : 0 ≤ (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) :=
      mul_nonneg (by linarith) h4
    linarith
  · intro c d hc hd ha hb hl hh i j hz near
    set h := time d - time c with hdef
    have hh0 : 0 < h := hg0.trans_le hl
    have hBh := f.pos h hh0
    have hW : S.W (τ*T/2) ≤ S.W h :=
      pow_le_pow_left₀ (f.pos _ hg0).le (f.mono (mem_Ioi.mpr hg0) (mem_Ioi.mpr hh0) hl) 2
    have hWh : 0 < S.W h := f.W_pos hh0
    have hcone : |(j:ℝ)-i| ≤ F.q*h := by
      rw [Nat.cast_one,div_one,mul_one] at cone
      exact hz.trans (cone.trans (mul_le_mul_of_nonneg_left hl g.q_pos.le))
    obtain ⟨h1,h2⟩ := allowed f (h := h) hu hr hTt near
    have hlow : 1 ≤ 1 + Real.log (2 + T / max 1 h) :=
      le_add_of_nonneg_right (log_nonneg (div_nonneg hT0.le (zero_le_one.trans (le_max_left _ _))))
    have h3 : allowance S T y u h i j ≤ Q := by
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hL))
      refine add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl ?_))
      calc T / max 1 h ≤ T / (τ*T/2) :=
            div_le_div_of_nonneg_left hT0.le hg0 (hl.trans (le_max_right _ _))
        _ = 2/τ := by field_simp
    have h4 := (cost c d hc hd ha hb (sub_pos.mp hh0) i j).2
    rw [← hdef] at h4
    obtain ⟨p,hp,hpc⟩ := h4 hcone
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h3 k) (zero_le_one.trans hC)).trans
        (hQ.trans hl))
    refine ⟨p,hp,hpc.trans ?_⟩
    have h5 := hsm τ T h hτ hτ1 hτT hh
    have h6 : C * S.errB h * allowance S T y u h i j^k ≤ K * τ^(S.a/2) * S.B T :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 k)
        (mul_nonneg (zero_le_one.trans hC) (f.errB_pos _).le)).trans h5
    have h7 : S.B h ≤ K * τ^(S.a/2) * S.B T := by
      refine le_trans ?_ h5
      have h8 : S.errB h = S.B h := by rw [Scales.errB,max_eq_right (hT.trans hl)]
      rw [h8]
      exact (le_mul_of_one_le_left hBh.le hC).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hlow)))
    have h9 : F.Φ h ((j:ℝ)-i) ≤ F.C * S.B h * 3^F.m := by
      refine (hpoly h (hh₀.trans hl) _ hcone).trans ?_
      have : |(j:ℝ)-i| / S.W h ≤ 2 := (div_le_iff₀ hWh).mpr (by linarith)
      gcongr
      linarith
    have hΦ := g.nonneg h ((j:ℝ)-i) hh0.le
    have h10 : (1+ε) * F.Φ h ((j:ℝ)-i) ≤ 2*F.C*3^F.m * (K * τ^(S.a/2) * S.B T) := by
      calc _ ≤ 2 * (F.C * S.B h * 3^F.m) := by
            refine mul_le_mul (by linarith) h9 hΦ (by norm_num)
        _ = 2*F.C*3^F.m * S.B h := by ring
        _ ≤ _ := by gcongr
    linarith

end TetrominoDeposition.Shells.GainSmall
