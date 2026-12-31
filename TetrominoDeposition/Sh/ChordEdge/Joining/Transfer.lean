/-
Le Chen. P:sh-chord B2. Transfer a selected rule to the reset interval law. Adapted from
Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Gluing
public import TetrominoDeposition.Sh.ChordEdge.Joining.Reach

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma reset {χ : Catalogue → ℤ × ℤ} (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω))
    (t : Time) :
    ∀ᵐ ω ∂P, χ (tape (early t (g ω))) = readChoice χ t 0 N B ω := by
  filter_upwards [htape] with ω hw
  change χ (atCut t (tape (g ω))) = _
  rw [hw,readChoice,show shift 0 (N ω) = N ω by ext; simp [shift],
    show shiftMarks 0 (B ω) = B ω by funext p; simp [shiftMarks]]
  rfl

def Kit.avg (k : Kit) (ρ : Measure Film) (b : Bool) : ℝ :=
  ∫ f, (k.ch b (early k.l f) : ℝ) ∂ρ

/-- The physical clock determines the cuts. All moment and drift estimates
use the normalized interval length r. -/
structure Stats (ρ : Measure Film) (k : Kit) (b : Bool) (v₀ M r C : ℝ)
    (drift : ℝ → Prop) : Prop where
  valid : pastLaw ρ k.l (k.goodSet b)ᶜ = 0
  int : Integrable (fun f => (k.ch b (early k.l f) : ℝ)) ρ
  int_sq : Integrable (fun f => (k.ch b (early k.l f) : ℝ)^2) ρ
  mean : drift (k.avg ρ b)
  lower : -r ≤ k.avg ρ b
  upper : k.avg ρ b ≤ r
  sq : (∫ f, (k.ch b (early k.l f) : ℝ)^2 ∂ρ) ≤ C*r^2
  short : (∫⁻ f, ENNReal.ofReal (k.sf v₀ b (early k.l f)) ∂ρ) ≤ ENNReal.ofReal (C*M)

def turn (d r : ℝ) (b : Bool) (x : ℝ) : Prop :=
  if b then (1-d/4)*r ≤ x else x ≤ (1-d)*r

def pair (μ : Measure Mark) (r : ℝ) (χ : Bool → Catalogue → ℤ × ℤ) : Kit :=
  ⟨chordTime μ r,fun b f => (χ b (tape f)).1,fun b f => (χ b (tape f)).2⟩

lemma transfer (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    (hc : Inputs μ ρ frames labels) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hr : 1 ≤ r)
    {χ : Bool → Catalogue → ℤ × ℤ} (hm : ∀ b, Measurable (χ b)) (b : Bool)
    (hsel :
      let t := chordTime μ r
      let Z := readChoice (χ b) t 0 N B
      let D := fun ω => ((Z ω).1 : ℝ)
      let S := fun ω => max (r*v - (Z ω).2) 0
      (∀ᵐ ω ∂P, passage (N ω) (B ω) 0 t (0 + (Z ω).1) 0 = ↑(Z ω).2) ∧
      Integrable D P ∧ Integrable (fun ω => (D ω)^2) P ∧ Integrable S P ∧
      turn d r b (∫ ω, D ω ∂P) ∧ (∫ ω, (D ω)^2 ∂P) ≤ C*r^2 ∧ (∫ ω, S ω ∂P) ≤ C*M) :
    Stats ρ (pair μ r χ) b (chordClock μ * v) M r C (turn d r b) := by
  let k := pair μ r χ
  let t := chordTime μ r
  let Z := readChoice (χ b) t 0 N B
  let D := fun ω => ((Z ω).1 : ℝ)
  obtain ⟨hp,hi,hj,hS,hd,hq,hs⟩ := hsel
  have hreset := reset (χ:=χ b) htape t
  have hm' : Measurable (fun f => χ b (tape (early t f))) :=
    (hm b).comp (tape_meas.comp (early_meas t))
  have hw : IdentDistrib (fun f => χ b (tape (early t f))) Z ρ P := by
    refine ⟨hm'.aemeasurable,(hm'.comp hg.measurable).aemeasurable.congr hreset,?_⟩
    rw [← hg.map_eq,Measure.map_map hm' hg.measurable]
    exact Measure.map_congr hreset
  have hD := hw.comp (measurable_of_countable (fun z : ℤ × ℤ => (z.1:ℝ)))
  have hD2 := hw.comp (measurable_of_countable (fun z : ℤ × ℤ => (z.1:ℝ)^2))
  have he : k.avg ρ b = ∫ ω, D ω ∂P := hD.integral_eq
  have hi' : Integrable (fun f => (k.ch b (early t f):ℝ)) ρ := hD.integrable_iff.mpr hi
  have hch : ∀ b, Measurable (k.ch b) := fun j => ((hm j).comp tape_meas).fst
  have hwt : ∀ b, Measurable (k.wt b) := fun j => ((hm j).comp tape_meas).snd
  have hb : ∀ᵐ ω ∂P, -radius μ N B r chordLeft ω ≤ D ω ∧
      D ω ≤ radius μ N B r chordRight ω := by
    filter_upwards [search_event h.1,hp] with ω hw hω
    rw [zero_add] at hω
    exact within hw.1 hω
  refine ⟨?_,hi',hD2.integrable_iff.mpr hj,he.symm ▸ hd,?_,?_,hD2.integral_eq.trans_le hq,?_⟩
  · change pastLaw ρ k.l (k.goodSet b)ᶜ = 0
    rw [← ((save_early ρ k.l).comp hg).measure_preimage
      (kit_goodSet_meas k hch hwt b).compl.nullMeasurableSet, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hreset,hp,htape,hg.quasiMeasurePreserving.ae (film_ready hc)]
      with ω hr' hp' ht' hw'
    simp only [Set.mem_preimage,Set.mem_compl_iff,not_not,Function.comp_apply]
    change probe (initialWindow t) (χ b (tape (early t (g ω)))).1 0
      (χ b (tape (early t (g ω)))).2 (tape (early t (g ω)))
    have hn : frames (g ω) = N ω := congrArg Prod.fst ht'
    have hm'' : (g ω).val.2 = B ω := congrArg Prod.snd ht'
    rw [zero_add] at hp'
    rw [probe_early_iff hw',hr',hn,hm'',hp']
  · have hL := radius_bounds (R:=chordLeft) hμ h hr (.inr rfl)
    rw [show (pair μ r χ).avg ρ b = _ from he,← hL.mean,← integral_neg]
    exact integral_mono_ae hL.int.neg hi (hb.mono fun _ hw => hw.1)
  · have hR := radius_bounds (R:=chordRight) hμ h hr (.inl rfl)
    exact he.trans_le ((integral_mono_ae hi hR.int (hb.mono fun _ hw => hw.2)).trans_eq hR.mean)
  · have hcost := hw.comp
      (measurable_of_countable (fun z : ℤ × ℤ => max (r*v - z.2) 0))
    have hv : (t:ℝ) * (chordClock μ * v) = r*v := by
      rw [Boxes.duration hμ (zero_le_one.trans hr)]
      field_simp
    change (∫⁻ f, ENNReal.ofReal (max ((t:ℝ)*(chordClock μ*v) -
      (χ b (tape (early t f))).2) 0) ∂ρ) ≤ _
    have hiS : Integrable (fun f => max (r*v - (χ b (tape (early t f))).2) 0) ρ :=
      hcost.integrable_iff.mpr hS
    rw [hv,← ofReal_integral_eq_lintegral_ofReal hiS
      (Eventually.of_forall fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hcost.integral_eq.trans_le hs)

end TetrominoDeposition.Sh.ChordEdge.Joining
