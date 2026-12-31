/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Assemble the six implications into S1 and S2
of P:sh-bar-contact (Chapter 20, using). Adapted from Sh/Scales/FromParts.lean for the upright
bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PartsTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightScales

open Graphical
universe u

private lemma relax_exp {C c D d z : ℝ} (hC : 0 < C) (hu : C ≤ D) (hl : d ≤ c)
    (hz : 1 ≤ z) : C * Real.exp (-(c*z)) ≤ D * Real.exp (-(d*z)) :=
  mul_le_mul hu (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hz)))) (Real.exp_pos _).le
      (hC.le.trans hu)

private lemma relax_ratios {B h : Time → ℝ} {C c D d ζ : ℝ}
    (hr : Upright.Scale.Ratios B h C c ζ) (hu : C ≤ D) (hl : d ≤ c) :
    Upright.Scale.Ratios B h D d ζ := by
  intro t T ht htT
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr t T ht htT
  have hx := div_nonneg T.coe_nonneg t.coe_nonneg
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hx _)),
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx _)).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_right hu hx),h₅⟩

private lemma relax_past {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {ν : Measure (Profile ℝ)} {g : ℝ → ℝ} {L B h : Time → ℝ} {cap v C D : ℝ}
    (he : Upright.Scale.Envelope g L B h cap) (hp : Upright.Scale.PastBounds P N ν v C B h) (hu : C ≤ D) :
    Upright.Scale.PastBounds P N ν v D B h := by
  intro t ht
  obtain ⟨p,q,r⟩ := hp t ht
  obtain ⟨hb,hh,_⟩ := he t ht
  have hB := zero_le_one.trans hb
  exact ⟨fun n => (p n).trans (mul_le_mul_of_nonneg_right hu
    (add_nonneg hB (mul_nonneg (abs_nonneg _) hh.le))),
    q.trans (mul_le_mul_of_nonneg_right hu hB),
    r.trans (mul_le_mul_of_nonneg_right hu hh.le)⟩

/-- Both enlargements in S1 make the failure event smaller. Keep the same
connection time and the same prescribed input. -/
private lemma displacement {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    {g : ℝ → ℝ} {L B h : Time → ℝ} {cap v C c F f D d : ℝ} {τ : Time → Time}
    (he : Upright.Scale.Envelope g L B h cap)
    (ht : ∀ T : Time, 1 ≤ T → (τ T : ℝ) ≤ C * T ∧ Tails.{u} v T (B T) (h T) C c ∧
      Connect.{u} v (τ T) (B T) (Upright.Scale.reach B h T) C)
    (hf : ∀ T : Time, 1 ≤ T → ∀ z : ℝ, 1 ≤ z →
      P.real {ω | Upright.Scale.Escape (N ω) T (F*z*Upright.Scale.reach B h T)} ≤ F * Real.exp (-(f*z)))
    (hC : 0 < C) (hF : 0 < F) (hc : C ≤ D) (hF' : F ≤ D) (h₁ : d ≤ c) (h₂ : d ≤ f) :
    Upright.Scale.Displacement P N v D d B h τ := by
  intro T hT
  obtain ⟨hb,hh,_⟩ := he T hT
  have hB := zero_le_one.trans hb
  have hw : 0 ≤ Upright.Scale.reach B h T := div_nonneg hB hh.le
  obtain ⟨_,tail,join⟩ := ht T hT
  constructor
  · intro z hz
    obtain ⟨s,l⟩ := tail Ω P N hn z hz
    have hle := relax_exp hC hc h₁ hz
    refine ⟨fun J hj => (s J hj).trans hle, fun p hp => (l p hp).trans hle, ?_⟩
    refine le_trans (measureReal_mono ?_) ((hf T hT z hz).trans (relax_exp hF hF' h₂ hz))
    rintro ω ⟨cs,x,hx,k,hk,ho⟩
    exact ⟨cs,x,hx,k,hk,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF' (zero_le_one.trans hz)) hw) ho⟩
  · intro x hx
    refine le_trans (measureReal_mono ?_) (join Ω P N hn x hx)
    intro ω ho
    exact lt_of_lt_of_le ho (WithBot.coe_le_coe.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hc hB) _))

/-- Q4. Choose the cap before the scales and all constants before the clock space. -/
theorem fromParts : FromParts.{u} := by
  intro a b c d e f q₀ q₁ q₂ q₃
  have hi : Inputs.{u} := ⟨q₀,q₁,q₂,q₃⟩
  obtain ⟨⟨g,L,ν,hm,reg⟩,rat⟩ := a hi
  obtain ⟨δ,hδ,hδ₁,aux⟩ := c hi b g L ν hm
  refine ⟨g,L,ν,hm.laws,hm.attains,hm.gain,hm.past,δ,hδ,hδ₁,?_⟩
  intro cap hcap
  obtain ⟨B,h,hr⟩ := reg cap ⟨hcap.1,hcap.2.trans hδ₁⟩
  have ha := aux cap hcap B h hr
  obtain ⟨bd,term⟩ := d hi g L ν hm B h cap hr ha
  have hrat := rat g L ν hm B h cap hr term
  obtain ⟨E,_,past⟩ := e hi g L ν hm B h cap hr ha bd term hrat
  obtain ⟨F,f',hF,hf,esc⟩ := f hi g L ν hm B h cap hr term hrat
  obtain ⟨R,r,ζ,_,hr',hζ,rates⟩ := hrat
  obtain ⟨C,k,τ,hC,hk,tail⟩ := term
  let D := max (max C F) (max R E)
  let m := min k (min f' r)
  have hu : C ≤ D := (le_max_left _ F).trans (le_max_left _ _)
  have hv : F ≤ D := (le_max_right C _).trans (le_max_left _ _)
  have hw : R ≤ D := (le_max_left _ E).trans (le_max_right _ _)
  have hx : E ≤ D := (le_max_right R _).trans (le_max_right _ _)
  have hl : m ≤ f' := (min_le_right _ _).trans (min_le_left _ _)
  have hn : m ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have he := hr.2.1
  refine ⟨B,h,τ,D,m,ζ,hC.trans_le hu,lt_min hk (lt_min hf hr'),hζ,he,
    relax_ratios rates hw hn,fun T ht => (tail T ht).1.trans
      (mul_le_mul_of_nonneg_right hu T.coe_nonneg),?_⟩
  intro Ω _ P _ N hc
  exact ⟨displacement hc he tail (esc Ω P N hc) hC hF hu hv (min_le_left _ _) hl,
    relax_past he (past Ω P N hc) hx⟩

end TetrominoDeposition.Sh.UprightScales
