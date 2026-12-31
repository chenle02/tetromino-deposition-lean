/-
Le Chen. A3, Chapter 20. Conditional success on the original sample and the uniform choice
of the three levels.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.Couple
public import TetrominoDeposition.Sh.CutMass.Addition.Controls

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Shells.Insertion
open Common (actual source)
open HistoryJoin (count count_meas)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {K : ℝ} {read : Reader} {q : Request} {k : Request → Rule}
  {T : Time} {z : Point} {r W b ξ B m v h L : ℝ} {G H : Set AxisZ}

def accept (T : Time) (z : Point) (r : ℝ) (G : Set AxisZ) :=
  restore T z r ⁻¹' G

lemma accepted (hn : Clocks P N) (hr : 0 < r) (hz : 0 ≤ z.1) (ht : z.1+r ≤ T)
    (hg : MeasurableSet G)
    (hl : (Common.box (z.1-T) z.2 r W).Local (fun X => X ∈ G)) (ha : 1-ξ ≤ (law P N).real G) :
    P.real {w | clip T z r W (N w) ∉ accept T z r G} ≤ ξ := by
  have hm : MeasurableSet {w | clip T z r W (N w) ∉ accept T z r G} :=
    ((clip_meas T z r W).comp hn.1) ((restore_meas T z r) hg).compl
  have h₁ : (law P N).real Gᶜ ≤ ξ := by
    have : IsProbabilityMeasure (law P N) := (model hn).probμ
    rw [probReal_compl_eq_one_sub hg]
    linarith
  rw [← (measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage hm.nullMeasurableSet]
  refine le_trans (le_of_eq ?_) h₁
  change _ = (model hn).μ.real Gᶜ
  rw [← (model hn).pres.measureReal_preimage hg.compl.nullMeasurableSet]
  apply measureReal_congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [windows hn hr hz ht W] with w hw
  exact (Iff.of_eq (hl _ _ hw.old hw.cut hw.same)).not.symm

lemma experiment (hn : Clocks P N) (hr : 0 < r) (hz : 0 ≤ z.1) (ht : z.1+r ≤ T)
    (hK : 1 ≤ K) (he : Extraction read)
    (hb : 0 < b) (ht' : b ≤ r/2) (hW : 4 ≤ W)
    (hc : A3.Change square (P.prod P) (pair N) (law P N) read k
      v r B W m ξ K (z.1-T) z.2 b L h) :
    Experiment T z v r W (m*B) b h L K ξ P N := by
  obtain ⟨q,G,H,hs,hj,_,hm,_,hf,hG,hl,ha,hH,hH',hsucc⟩ := hc
  let add := extra T z r read k q
  let out := fun w : Ω × Seeds Unit => N w.1 + add (clip T z r W (N w.1),w.2)
  have hm' : Measurable add := extra_meas T z r hf.1
  have ho : Measurable out := (hn.1.comp measurable_fst).add
    (hm'.comp ((((clip_meas T z r W).comp hn.1).comp measurable_fst).prodMk measurable_snd))
  have ha' := couple hn hr hz ht hK hm hf he hs hj hb ht' hW
  have had := dominated hn hK hm hf ho (a := z.1-T) (ha'.mono fun _ hw => hw.1)
  have hg : ∀ᵐ w ∂P.prod (uniforms Unit),
      good (N w.1) ∧ regular (out w) ∧ Adds T z b W (N w.1) (out w) :=
    project (P := P) (ha'.mono fun _ hw => hw.2.2)
  have hgood := good_of_density hn (hg.mono fun _ hw => hw.2.1) had
  let E := (Anchor.axis ∘ out) ⁻¹' H
  refine ⟨accept T z r G,(restore_meas T z r) hG,accepted hn hr hz ht hG hl ha,
    Seeds Unit,inferInstance,uniforms Unit,inferInstance,add,hm',?_,had,E,
    (Anchor.axis_meas.comp ho) hH.1,?_,?_⟩
  · filter_upwards [hg,hgood] with w hw hn' using ⟨hw.1,hn',hw.2.2⟩
  · have hpass : ∀ᵐ w ∂P.prod P, clip T z r W (N w.2) ∈ accept T z r G →
        1/2 ≤ (uniforms Unit).real {s | (w.2,s) ∈ E} := by
      filter_upwards [windows hn hr hz ht W,hsucc,Measure.ae_ae_of_ae_prod ha'] with w hw hs' hp h
      have h₁ := hs' ((Iff.of_eq (hl _ _ hw.old hw.cut hw.same)).mpr h)
      refine h₁.trans_eq (measureReal_congr (eventuallyEqSet_iff.mpr ?_))
      filter_upwards [hp] with s hh
      let X := result N read k q (z.1-T) (w,s)
      have hx : RegularAxis X := hh.2.1
      refine Iff.of_eq (hH' X (Anchor.axis (out (w.2,s))) hx
        (Anchor.axis_regular hh.2.2.2.1) ?_)
      intro t htime i _
      have hu : t ≤ z.1-T+b := htime.2
      have h₀ : ¬ 0 < t := by linarith
      have hd : X.2 = (Anchor.axis (out (w.2,s))).2 := hh.1
      simp only [Launch,ite_eq_right h₀,hd]
    exact (Measure.ae_ae_of_ae_prod hpass).exists.choose_spec
  · filter_upwards [hg] with w hw e
    exact controls (by linarith) ((hH.2 _ (Anchor.axis_regular hw.2.1)).mp e)

/-- L:sh-a3 from IV.1(1) and A2. Choose the thresholds on one reference
law and transport them to each realization before drawing the addition. -/
theorem fromInputs : FromInputs.{u} := by
  intro h₁ h₂ g S hg hS m ξ hm hξ
  obtain ⟨Ω,_,P,_,N,_,hn⟩ := inputs_exist.{u} (Measure.dirac (10,false))
  let D := supply h₁ h₂ hn.1 hg hS
  obtain ⟨K,hK,h⟩ := A3.select_levels D hm hξ
  obtain ⟨r₀,h₀⟩ := eventually_atTop.mp h
  refine ⟨max 1 r₀,K,le_max_left _ _,hK,?_⟩
  intro r hr T z hz ht
  obtain ⟨hW,hB,b,L,hb,hbr,hL,H⟩ := h₀ r ((le_max_right _ _).trans hr)
  obtain ⟨x,hx,hx',hfit⟩ := H (z.1-T) z.2
  refine ⟨b,x,L,hb,hbr,hx,hx',hL,?_⟩
  intro Ω' _ P' _ N' hn'
  obtain ⟨read,k,R⟩ := rules hn' hg
  have hfit' : A3.Fit square (law P' N') (g 0) (S.B r) (S.W r) m ξ K (z.1-T) z.2 b L x := by
    rw [← law_eq hn.1 hn']
    exact hfit
  exact experiment hn' (by linarith) hz ht hK R.extract hb hbr hW
    (A3.change_at R hb hbr hW hm hB hK hx hx' hfit')

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
