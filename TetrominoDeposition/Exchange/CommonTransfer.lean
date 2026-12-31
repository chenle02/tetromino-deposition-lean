/-
Le Chen. The event of P:tt-common for the clocks of the price family. Book, Chapter 16.
The clock space is mapped to films, films are shifted by the horizon, and only the law of
films enters the bound.
-/
module

public import TetrominoDeposition.Exchange.FilmShift
public import TetrominoDeposition.Exchange.WinnersMeet
public import TetrominoDeposition.Exchange.TimesRare

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Shells.Variables (Scales)
open Graphical (Counts Time good)
open Cell.Chord (Film frames flags)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}

/-- The slab of the price family has a common site, on some continuation of the axis. -/
def GoodSlab (n : Counts) (b : Cell.Bits) (hor : Time) (W β : ℝ) : Prop :=
  ∃ Y, Shifted n b hor Y ∧ Selected.Together hor W β Y

lemma film_slab {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) (hor : Time) (W β : ℝ) :
    ρ {f | ¬ GoodSlab (frames f) (flags f) hor W β} ≤
      (ρ.prod ρ) {w | ¬ Selected.Together hor W β (Prod.map half half w)} := by
  obtain ⟨Φ,hΦ,he⟩ := film_shift hρ (-(hor:ℝ)) 0
  set A := {f | ¬ GoodSlab (frames f) (flags f) hor W β} with hA
  set E := {w | ¬ Selected.Together hor W β (Prod.map half half w)} with hE
  have h1 : ρ A = (ρ.prod ρ) (univ ×ˢ A) := by rw [Measure.prod_prod,measure_univ,one_mul]
  have h2 : (ρ.prod ρ) (Φ ⁻¹' E) ≤ (ρ.prod ρ) E := by
    calc _ ≤ (ρ.prod ρ) (Φ ⁻¹' toMeasurable (ρ.prod ρ) E) :=
          measure_mono (preimage_mono (subset_toMeasurable _ _))
      _ = _ := by rw [hΦ.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
          measure_toMeasurable]
  rw [h1]
  refine (measure_mono_ae ?_).trans h2
  filter_upwards [he] with w hw hwA
  intro hT
  refine hwA.2 ⟨_,fun t ht i e => ?_,hT⟩
  rw [hw.2 (t+hor) i e]
  have e1 : t+(hor:ℝ)+-(hor:ℝ) = t := by ring
  rw [e1,add_zero]
  simp only [Launch,if_neg ht.not_gt]
  rfl

/-- One bound for all horizons, for the original clocks. -/
lemma clock_slab (hN : MarkedClocks α P N B) {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) (hor : Time) (W β : ℝ) :
    P {ω | ¬ GoodSlab (N ω) (B ω) hor W β} ≤
      (ρ.prod ρ) {w | ¬ Selected.Together hor W β (Prod.map half half w)} := by
  obtain ⟨f,hf,he⟩ := Cell.Chord.onto_model hN hρ
  refine le_trans ?_ (film_slab hρ hor W β)
  set A := {f | ¬ GoodSlab (frames f) (flags f) hor W β} with hA
  calc _ ≤ P (f ⁻¹' toMeasurable ρ A) := by
        refine measure_mono_ae ?_
        filter_upwards [he] with ω hω hb
        refine subset_toMeasurable ρ A ?_
        have h1 : frames (f ω) = N ω := congrArg Prod.fst hω
        have h2 : flags (f ω) = B ω := congrArg (fun r : Cell.Catalogue =>
          fun p => (r.2 p).2) hω
        change ¬ GoodSlab (frames (f ω)) (flags (f ω)) hor W β
        rw [h1,h2]
        exact hb
    _ = _ := by rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]

/-- The scale after half of the extra power contains all allowed lists. -/
lemma scale_room {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) {ζ g : ℝ} (hζ : 0 < ζ)
    (hg : g < S.a*ζ) : ∀ᶠ n : ℕ in atTop,
      4 * (n:ℝ)^g * S.W n ≤ S.W ((n:ℝ)^(1+ζ/2)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(S.a*ζ-g)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hR := hS.R_ge
  filter_upwards [ht.eventually_ge_atTop (4*S.R^2),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop S.t₀] with n h1 h2 h3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0:ℝ) < n := by linarith
  have hle : (n:ℝ) ≤ (n:ℝ)^(1+ζ/2) := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hB := hS.pos n hn0
  have hr := (hS.ratios _ _ h3 hle).1
  have hq : (n:ℝ)^(1+ζ/2)/n = (n:ℝ)^(ζ/2) := by
    rw [Real.rpow_add hn0,Real.rpow_one,mul_div_cancel_left₀ _ hn0.ne']
  rw [hq,← Real.rpow_mul hn0.le,le_div_iff₀ hB] at hr
  have hp : (0:ℝ) ≤ (n:ℝ)^(ζ/2*S.a)/S.R*S.B n := by positivity
  have hsq := pow_le_pow_left₀ hp hr 2
  change 4*(n:ℝ)^g*(S.B n)^2 ≤ (S.B ((n:ℝ)^(1+ζ/2)))^2
  refine le_trans ?_ hsq
  have e1 : ((n:ℝ)^(ζ/2*S.a))^2 = (n:ℝ)^(S.a*ζ-g)*(n:ℝ)^g := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  rw [mul_pow,div_pow,e1]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have hgp : (0:ℝ) < (n:ℝ)^g := by positivity
  nlinarith

/-- The slack of X04 is below the power allowed at the common site. -/
lemma slack_room (b : ℝ) {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    5 * Real.log (2+n)^b + 5 ≤ ((n:ℝ)^(1+ζ))^ε := by
  obtain ⟨C,hC,h⟩ := log_power b hε
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ζ*ε)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop (5*C+5),eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0:ℝ) < n := by linarith
  have h4 : (1:ℝ) ≤ (n:ℝ)^ε := Real.one_le_rpow hn hε.le
  have e : ((n:ℝ)^(1+ζ))^ε = (n:ℝ)^(ζ*ε)*(n:ℝ)^ε := by
    rw [← Real.rpow_mul hn0.le,← Real.rpow_add hn0]; congr 1; ring
  rw [e]
  nlinarith

end TetrominoDeposition.Exchange
