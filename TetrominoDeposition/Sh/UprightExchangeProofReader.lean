/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. Measurable versions of X, its cap and Y on one
space of films. Every realization of the rate-one clocks reads its three fields there. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeTarget
public import TetrominoDeposition.Bar.BarIdentities
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Mix.ZeroTails.Box
public import TetrominoDeposition.Exchange.WitnessCap
public import TetrominoDeposition.Exchange.TimesCuts

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Graphical (Counts Time Clocks good)
open Exchange (Cut cuts)
open Cell.Chord (Film frames flags)

universe u

/-- The three fields at one cut, in book units. -/
def full (d : Cuts.Data) (m : Counts) (o : Cut) : ℝ := (d.atCut m o).data.X o.2
def kept (d : Cuts.Data) (L : ℝ) (m : Counts) (o : Cut) : ℝ := (d.atCut m o).data.XL o.2 L
def meet (d : Cuts.Data) (m : Counts) (o : Cut) : ℝ := (d.atCut m o).Y

/-- A version of the three fields at one realization, on the whole horizon. -/
structure Reads {E : Type*} (d : Cuts.Data) (L : ℝ) (x c y : Cut × E → ℝ)
    (m : Counts) (e : E) : Prop where
  good : good m
  full : ∀ o : Cut, o.1 ∈ Ioo 0 (d.H : ℝ) → x (o,e) = full d m o
  kept : ∀ o : Cut, o.1 ∈ Ioo 0 (d.H : ℝ) → c (o,e) = kept d L m o
  meet : ∀ o : Cut, o.1 ∈ Ioo 0 (d.H : ℝ) → y (o,e) = meet d m o
  range : ∀ o : Cut, 0 ≤ c (o,e) ∧ c (o,e) ≤ x (o,e) ∧ 0 ≤ y (o,e)

lemma cut_time {d : Cuts.Data} {o : Cut} (ho : o.1 ∈ Ioo 0 (d.H : ℝ)) :
    ((d.H : ℝ) - o.1).toNNReal ≤ d.H :=
  Real.toNNReal_le_iff_le_coe.mpr (by linarith [ho.1])

/-- The family at size two is only used for its measurable fields. Its
horizon is exactly H, so no asymptotic estimate enters. -/
lemma reader (U : PriceUnits) {E : Type u} [MeasurableSpace E] {R : Measure E}
    [IsProbabilityMeasure R] {N : E → Counts} (hN : Clocks R N) (d : Cuts.Data)
    (hH : 0 < (d.H : ℝ)) {L : ℝ} (hL : 0 < L) :
    ∃ x c y : Cut × E → ℝ, Measurable x ∧ Measurable c ∧ Measurable y ∧
      ∀ᵐ e ∂R, Reads d L x c y (N e) e := by
  let z := Real.log d.H / Real.log 2 - 1
  have he : ((2 : ℕ) : ℝ) ^ (1 + z) = d.H := by
    unfold z
    rw [add_sub_cancel, Nat.cast_ofNat, Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hH]
  obtain ⟨G,hG⟩ := Bar.exists_goodSet hN z
  let s := (Bar.barFamily N (fun _ => 0) z 0 G).sample 2 (uprightOffers d.list)
  have hr : s.Regular := Bar.barRegular (Bar.cutScoresMeas Bar.scoresMeas)
    (Bar.familyPrice Bar.scoresMeas) Bar.familyMeas E R N _ z _ G hN hG 2 _
  have h4 : 0 < 4*L := by positivity
  refine ⟨fun p => s.price p.1 p.2 / 16,fun p => s.capped (4*L) p.1 p.2 / 16,
    fun p => s.meeting p.1 p.2,hr.price.div_const 16,(hr.capped _).div_const 16,hr.meeting,?_⟩
  filter_upwards [hG.2.1] with e hw
  have hm := hG.2.2.1 e hw
  refine ⟨hm,fun o ho => ?_,fun o ho => ?_,fun o _ => ?_,fun o => ⟨?_,?_,?_⟩⟩
  · have hh := (U _ hm _ _ (cut_time ho) d.list o).2.2.1
    simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw]
    exact hh
  · have hh := (U _ hm _ _ (cut_time ho) d.list o).2.2.2 L hL
    simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw]
    exact hh
  · simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw]
    rfl
  · exact div_nonneg (hr.capped_nonneg _ _ _ h4) (by norm_num)
  · exact div_le_div_of_nonneg_right (hr.capped_le _ _ _ h4) (by norm_num)
  · exact hr.meeting_nonneg _ _

/-- One version on films for all clock spaces, chosen before the space. -/
lemma versions (U : PriceUnits) {E : Type} [MeasurableSpace E] {R : Measure E}
    [IsProbabilityMeasure R] {M : E → Counts} (hM : Clocks R M) (d : Cuts.Data)
    (hH : 0 < (d.H : ℝ)) {L : ℝ} (hL : 0 < L) :
    ∃ (μ : Measure Film) (_ : IsProbabilityMeasure μ) (x c y : Cut × Film → ℝ),
      MarkedClocks 1 μ frames flags ∧ Measurable x ∧ Measurable c ∧ Measurable y ∧
      ∀ᵐ e ∂μ, Reads d L x c y (frames e) e := by
  obtain ⟨μ,hμ,hm,-⟩ := Cell.Chord.build_model (Mix.ZeroTails.all_sticky hM)
  obtain ⟨x,c,y,hx,hc,hy,h⟩ := reader U hm.1 d hH hL
  exact ⟨μ,hμ,x,c,y,hm,hx,hc,hy,h⟩

lemma pull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) {μ : Measure Film} [IsProbabilityMeasure μ]
    (hm : MarkedClocks 1 μ frames flags) {d : Cuts.Data} {L : ℝ} {x c y : Cut × Film → ℝ}
    (h : ∀ᵐ e ∂μ, Reads d L x c y (frames e) e) :
    ∃ f : Ω → Film, MeasurePreserving f P μ ∧ ∀ᵐ ω ∂P, Reads d L x c y (N ω) (f ω) := by
  obtain ⟨f,hf,ht⟩ := Cell.Chord.onto_model (Mix.ZeroTails.all_sticky hN) hm
  refine ⟨f,hf,?_⟩
  filter_upwards [ht,hf.quasiMeasurePreserving.ae h] with ω hω hh
  have e : frames (f ω) = N ω := congrArg Prod.fst hω
  rwa [e] at hh

/-! ### The product with the cut measure -/

lemma inside_age (H : ℝ) : ∀ᵐ o ∂cuts 1 H, o.1 ∈ Ioo 0 H :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Ioo) _)

/-- Read one field of a version on another space, over any set of cuts. -/
lemma transfer {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MeasurePreserving f P μ) {H : ℝ} {x : Cut × E → ℝ} (hx : Measurable x)
    {F : Cut × Ω → ℝ} (he : ∀ᵐ ω ∂P, ∀ o : Cut, o.1 ∈ Ioo 0 H → x (o,f ω) = F (o,ω))
    (U : Set Cut) :
    let ν := (cuts 1 H).restrict U
    (Integrable F (ν.prod P) ↔ Integrable x (ν.prod μ)) ∧
      ∫ p, F p ∂ν.prod P = ∫ p, x p ∂ν.prod μ := by
  intro ν
  have hg : MeasurePreserving (Prod.map id f) (ν.prod P) (ν.prod μ) :=
    (MeasurePreserving.id ν).prod hf
  have ha : x ∘ Prod.map id f =ᵐ[ν.prod P] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (inside_age H)),
      Measure.quasiMeasurePreserving_snd.ae he] with p hp hh
    exact hh p.1 hp
  refine ⟨(integrable_congr ha).symm.trans (hg.integrable_comp hx.aestronglyMeasurable),?_⟩
  rw [← integral_congr_ae ha,← hg.map_eq,
    integral_map hg.measurable.aemeasurable hx.aestronglyMeasurable]
  rfl

end TetrominoDeposition.Sh.Upright.Matching.Supply
