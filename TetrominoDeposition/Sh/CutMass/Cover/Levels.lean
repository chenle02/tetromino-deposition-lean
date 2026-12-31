/- Le Chen. B2–B4. Dyadic levels and the union over deterministic origins, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Comparison
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Cover

variable {d : Data} {S : Scales} {d₁ d₂ n C₀ c₀ C₅ J : ℝ}

/-- As in Exchange/CutsOrigin. -/
lemma radii (hn : 1 ≤ n) (he : 0 ≤ d₂) {j : ℕ} (hj : j ∈ levels n d₁ d₂) :
    n^d₁ ≤ radius j ∧ radius j ≤ n^d₂ := by
  have hn₀ := zero_lt_one.trans_le hn
  have h2 := Real.log_pos one_lt_two
  have hl := Real.log_nonneg hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  have h₃ := (div_le_iff₀ h2).mp (Nat.ceil_le.mp h₁)
  have h₄ := (le_div_iff₀ h2).mp ((Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp h₂))
  have hr : radius j = Real.exp (j*Real.log 2) := by
    rw [radius,← Real.exp_log (show (0:ℝ) < 2^j by positivity),Real.log_pow]
  rw [hr,Real.rpow_def_of_pos hn₀,Real.rpow_def_of_pos hn₀,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

/-- The loss of one comes from rounding the two endpoints. -/
lemma level_card (hn : 1 ≤ n) (h₁ : 0 < d₁) (d₂ : ℝ) :
    (d₂-d₁)/Real.log 2 * Real.log n - 1 ≤ ((levels n d₁ d₂).card : ℝ) := by
  have h₂ := Real.log_pos one_lt_two
  have hl := Real.log_nonneg hn
  rw [levels,Nat.card_Ico]
  have ha := Nat.lt_floor_add_one (d₂*Real.log n/Real.log 2)
  have hb := Nat.ceil_lt_add_one (show 0 ≤ d₁*Real.log n/Real.log 2 by positivity)
  set a := ⌊d₂*Real.log n/Real.log 2⌋₊
  set b := ⌈d₁*Real.log n/Real.log 2⌉₊
  have h : ((a+1:ℕ):ℝ) ≤ ((a+1-b:ℕ):ℝ)+b := by
    exact_mod_cast (show a+1 ≤ a+1-b+b by omega)
  push_cast at h
  rw [show (d₂-d₁)/Real.log 2 * Real.log n =
      d₂*Real.log n/Real.log 2 - d₁*Real.log n/Real.log 2 by ring]
  linarith

def rate (d₁ d₂ : ℝ) : ℝ := (d₂-d₁)/Real.log 2 / 2

lemma rate_pos (h : d₁ < d₂) : 0 < rate d₁ d₂ :=
  half_pos (div_pos (sub_pos.mpr h) (Real.log_pos one_lt_two))

lemma many (h₁ : 0 < d₁) (h₂ : d₁ < d₂) :
    ∀ᶠ n : ℝ in atTop, (levels n d₁ d₂).Nonempty ∧
      rate d₁ d₂ * Real.log n ≤ ((levels n d₁ d₂).card : ℝ) := by
  have hp := rate_pos h₂
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1/rate d₁ d₂)] with n hn hl
  have h : 1 ≤ rate d₁ d₂ * Real.log n := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hl
  have hi := level_card hn h₁ d₂
  have hc : rate d₁ d₂ * Real.log n ≤ ((levels n d₁ d₂).card : ℝ) := by
    unfold rate at *
    linarith
  exact ⟨Finset.card_pos.mp (by exact_mod_cast (zero_lt_one.trans_le (h.trans hc))),hc⟩

lemma room (h₂ : d₂ < 1/2) :
    ∀ᶠ x : ℝ in atTop, 29*x^d₂ ≤ Real.sqrt x - 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h₂)).eventually_ge_atTop 30,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).eventually_ge_atTop 30]
    with x hx h h'
  have hx₀ := zero_lt_one.trans_le hx
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ x^d₂ by positivity)
  rw [← Real.rpow_add hx₀,sub_add_cancel] at hmul
  rw [Real.sqrt_eq_rpow]; linarith

lemma band_card (hd : d.Allowed S C₀ c₀) (h₅ : 1 ≤ C₅) :
    ((band d C₅).card : ℝ) ≤ (6*C₅) * d.n^(2*C₀) := by
  have ht : 1 ≤ (d.T : ℝ) := hd.1.trans hd.2.1
  have hn := zero_lt_one.trans_le hd.1
  have h₁ : 0 ≤ ⌈Real.sqrt d.n - 1⌉ := Int.ceil_nonneg (by
    linarith [Real.one_le_sqrt.mpr hd.1])
  have h₂ : 0 ≤ ⌈(d.T : ℝ)⌉ := Int.ceil_nonneg d.T.2
  have h₃ : 0 ≤ ⌊C₅ * (d.T : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hx : ((⌈(d.T : ℝ)⌉ - 1 + 1 - ⌈Real.sqrt d.n - 1⌉).toNat : ℝ) ≤ 2*d.T := by
    have hi : (⌈(d.T : ℝ)⌉ - 1 + 1 - ⌈Real.sqrt d.n - 1⌉).toNat ≤ ⌈(d.T : ℝ)⌉.toNat := by omega
    refine (Nat.cast_le.mpr hi).trans ?_
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h₂]
    linarith [Int.ceil_lt_add_one (d.T : ℝ)]
  have hy : ((⌊C₅ * (d.T : ℝ)⌋ + 1 - -⌊C₅ * (d.T : ℝ)⌋).toNat : ℝ) ≤ 3*C₅*d.T := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    nlinarith [Int.floor_le (C₅ * (d.T : ℝ))]
  rw [band,Finset.card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul]
  have hw : 0 ≤ 2*(d.T : ℝ) := by positivity
  calc _ ≤ 2*d.T * (3*C₅*d.T) := mul_le_mul hx hy (by positivity) hw
       _ = 6*C₅*((d.T : ℝ)^2) := by ring
       _ ≤ 6*C₅*((d.n^C₀)^2) := by gcongr; exact hd.2.2.1
       _ = _ := by rw [show 2*C₀ = C₀*2 by ring,Real.rpow_mul hn.le,Real.rpow_two]

lemma simultaneous {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C : ℝ} (hC : 0 < C) (hd : d.Allowed S C₀ c₀) (h₅ : 1 ≤ C₅)
    (f : Ω → Index → Prop) (h : ∀ ix ∈ band d C₅,
      P.real {ω | ¬ f ω ix} ≤ C * d.n^(-(J+2*C₀))) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (6*C₅*C) * d.n^(-J) ∧
      ∀ ω ∈ E, ∀ ix ∈ band d C₅, f ω ix := by
  let A := fun ix => {ω | ¬ f ω ix}
  have hn := zero_lt_one.trans_le hd.1
  have hu : P.real (⋃ ix ∈ band d C₅, A ix) ≤ 6*C₅*C * d.n^(-J) := by
    refine (measureReal_biUnion_finset_le _ A).trans ((Finset.sum_le_sum h).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (band_card hd h₅) (by positivity :
      0 ≤ C * d.n^(-(J+2*C₀)))).trans_eq ?_
    calc _ = 6*C₅*C*(d.n^(2*C₀)*d.n^(-(J+2*C₀))) := by ring
         _ = _ := by rw [← Real.rpow_add hn, show 2*C₀ + -(J+2*C₀) = -J by ring]
  obtain ⟨E,hE,hP,hf⟩ := avoid hu
  exact ⟨E,hE,hP,fun ω hω ix hi => Classical.byContradiction fun hx =>
    hf ω hω (mem_iUnion.mpr ⟨ix,mem_iUnion.mpr ⟨hi,hx⟩⟩)⟩

end Cover

end TetrominoDeposition.Sh.Cuts.Parts
