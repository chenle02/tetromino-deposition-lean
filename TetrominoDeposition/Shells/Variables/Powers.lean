/-
Le Chen. The upper envelope at large scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Exponents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

lemma power_cone (s : S.Physical V) (f : F.Valid S V B₀)
    (hσ : 2*σ*((6:ℕ):ℝ)+S.b*((2:ℕ):ℝ) < 1) :
    ∀ᶠ t : ℝ in atTop, (t^(2*σ))^6*S.W t ≤ min (speedCap F) F.δ*t := by
  let q := min (speedCap F) F.δ
  have hq := lt_min (cap_pos f) f.δ_pos
  let C := S.R^2*S.W S.t₀
  filter_upwards [eventually_ge_atTop S.t₀,Ordered.absorb_power (C/q) hσ] with t ht hp
  have ht' := s.t₀_pos.trans_le ht
  have h1 := s.smallWidth le_rfl ht
  have h2 := Real.rpow_le_rpow (div_pos ht' s.t₀_pos).le
    (div_le_self ht'.le s.t₀_ge) s.b_pos.le
  have h3 := pow_le_pow_left₀ (mul_nonneg s.R_pos.le (Real.rpow_nonneg
    (div_pos ht' s.t₀_pos).le _)) (mul_le_mul_of_nonneg_left h2 s.R_pos.le) 2
  have h4 := h1.trans (mul_le_mul_of_nonneg_right h3 (s.W_pos s.t₀_pos).le)
  refine (mul_le_mul_of_nonneg_left h4 (by positivity :
    0 ≤ (t^(2*σ))^(6:ℕ))).trans ?_
  rw [Real.rpow_one,Real.rpow_add ht',Real.rpow_mul_natCast ht'.le,
    Real.rpow_mul_natCast ht'.le,div_mul_eq_mul_div] at hp
  have h5 := (div_le_iff₀' hq).mp hp
  unfold C at h5
  linarith only [h5]

lemma reserve_small {θ : ℝ} (z : Tuning D σ)
    (hθ : 0 < θ) (j : ℕ) (hr : 1 ≤ radius j)
    (ht : θ*radius j ≤ t) (h1 : 1/θ ≤ t) (h2 : M ≤ t^σ) :
    reserve σ M j t ≤ t^(2*σ) := by
  have h0 := (mul_pos hθ (radius_pos j)).trans_le ht
  have hh : stretch j t ≤ t := max_le (div_le_self h0.le hr)
    (((div_le_div_iff₀ h0 hθ).mpr (by rw [mul_comm,one_mul]; exact ht)).trans h1)
  rw [two_mul,Real.rpow_add h0]
  exact mul_le_mul h2 (Real.rpow_le_rpow (zero_le_one.trans (stretch_lo j h0)) hh z.pos.le)
    (Real.rpow_nonneg (zero_le_one.trans (stretch_lo _ h0)) _) (Real.rpow_nonneg h0.le _)

lemma power_sites (hσ : 0 < σ) (hp : P ≤ d*(2*σ*(N:ℝ)))
    (hn : 1 ≤ n) (ht : n^d ≤ t) : n^P ≤ (t^(2*σ))^N := by
  have hn' := zero_le_one.trans hn
  have hx := Real.rpow_nonneg hn' d
  refine (Real.rpow_le_rpow_of_exponent_le hn hp).trans ?_
  rw [Real.rpow_mul hn',Real.rpow_mul_natCast hx]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx _) (Real.rpow_le_rpow hx ht (by positivity)) _

end TetrominoDeposition.Shells.Variables
