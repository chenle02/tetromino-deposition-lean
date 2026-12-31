/- Le Chen. Compare the capped mass on the bulk with the full mass in R4. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.AtCuts
public import TetrominoDeposition.Sh.PositiveCuts.Moments
public import TetrominoDeposition.Ring.VarianceClocks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore

abbrev Higher := ULift.{u} Clock

def high (M : Swap.Space) : Measure Higher.{u} := M.μ.map ULift.up

def countHigh (y : Higher.{u}) := Swap.counts y.down

def liftCut : Cut × Clock ≃ᵐ Cut × Higher.{u} :=
  (MeasurableEquiv.refl Cut).prodCongr MeasurableEquiv.ulift.symm

variable {M : Swap.Space} {t : Swap.Trial}

lemma up (M : Swap.Space) : MeasurePreserving ULift.up M.μ (high.{u} M) :=
  ⟨measurable_up,rfl⟩

lemma high_prob (hM : M.Law) : IsProbabilityMeasure (high.{u} M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hM.1

lemma clocks (hM : M.Law) : Clocks (high.{u} M) countHigh := by
  have h : MeasurePreserving ULift.down (high.{u} M) M.μ :=
    MeasurePreserving.symm MeasurableEquiv.ulift.symm (up M)
  have := hM.1
  have : IsProbabilityMeasure (high.{u} M) := high_prob hM
  exact Ring.pull_clocks hM.2.1 h

def amount (t : Swap.Trial) (k : Bool) (x : Cut × Clock) :=
  xpart t k x + ypart t k x

def single (t : Swap.Trial) (k : Bool) :=
  (t.volume.prod t.M.μ).withDensity fun x => ENNReal.ofReal (amount t k x)

/-- The same deterministic weight with the cap removed. The universe
lift changes neither the clock nor its cut. -/
lemma compare (hm : t.M.Law) (ht : 0 < t.T) (ha : t.Allowed) (k : Bool)
    {U : Set (Cut × Higher.{u})} (hu : MeasurableSet U) :
    single t k (liftCut ⁻¹' U) ≤ Refill.mass (high t.M) countHigh (specimen t k) U := by
  let d := specimen t k
  let ν := cuts 1 d.T
  have := hm.1
  have : IsProbabilityMeasure (high.{u} t.M) := high_prob hm
  have : SigmaFinite ν := Refill.sigma d.T
  have hp : MeasurePreserving liftCut (ν.prod t.M.μ) (ν.prod (high.{u} t.M)) :=
    (MeasurePreserving.id ν).prod (up t.M)
  have hv : t.volume ≤ ν := by
    have he : (d.T : ℝ) = t.T := Real.coe_toNNReal _ ht.le
    unfold ν
    rw [he]
    exact Measure.restrict_le_self
  have ht' : 0 < d.T := Real.toNNReal_pos.mpr ht
  have hs : Separated d.A d.right := fun i _ => ((ha k).2 i).1
  have he : ∀ᵐ x ∂ν.prod t.M.μ, amount t k x ≤ d.weight (Swap.counts x.2) x.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Refill.ages d.T),
      Measure.quasiMeasurePreserving_snd.ae (depth_and_good hm.2.1).2] with x hx hg
    exact add_le_add_left (clip_bounds ht' hs (cap_pos t.B.b₀ t.n) hg hx).2 _
  unfold single Refill.mass
  rw [withDensity_apply _ (liftCut.measurable hu),withDensity_apply _ hu,
    ← hp.setLIntegral_comp_preimage_emb liftCut.measurableEmbedding]
  refine (lintegral_mono' (Measure.restrict_mono le_rfl (Measure.prod_mono hv le_rfl))
    (le_refl _)).trans ?_
  exact lintegral_mono_ae ((ae_restrict_of_ae he).mono fun _ h => ENNReal.ofReal_le_ofReal h)

/-- Remove null exceptions before selecting the measurable event on which
we will quantify over all cuts in the exchange argument. -/
lemma keep {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Prop}
    {s : Set α} {b : ℝ≥0∞} (hs : μ s ≤ b)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x) :
    ∃ U : Set α, MeasurableSet U ∧ μ Uᶜ ≤ b ∧ ∀ x ∈ U, f x := by
  let e := {x | ¬(x ∉ s → f x)}
  have h : μ e = 0 := ae_iff.mp hf
  refine ⟨(toMeasurable μ (s ∪ e))ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measure_toMeasurable]
    exact (measure_union_le s e).trans (by rwa [h,add_zero])
  · intro x hx
    have hh := mt (fun he => subset_toMeasurable μ (s ∪ e) he) hx
    exact (not_not.mp (fun hn => hh (Or.inr hn))) (fun hs' => hh (Or.inl hs'))

end TetrominoDeposition.Sh.SquareMatch.Build
