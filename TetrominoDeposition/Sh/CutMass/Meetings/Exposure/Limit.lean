/- Le Chen. V.1. Passing to disjoint histories on fine meshes. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Patch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

variable {m n : ℕ} {T a t L v W H : ℝ} {A : Sources} {right : Bool}
  {c : Fin m → Layer} {b : Fin m → ℤ} {B E F : Set AxisZ}
  {D : Fin n → Finset ℤ} {x y f : RecordZ}
  {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

lemma fine (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E)
    (hF : Reads (missed v T a t W H A right c b) F)
    (hB : Reads (sees T A right c b) B)
    {C : ∀ n : ℕ, (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ (n : ℕ) i, Reads (pattern T A right c b a (t/n) i) (C n i))
    (hw : (x,f) ∈ F) :
    ∀ᶠ n : ℕ in atTop, ((x,f),y) ∈ Alternate a (t/n) B E (C n) := by
  have hreg := hs.1.axis hf
  obtain ⟨q,hq,hl,p,hp,h⟩ := (hF.2 _ hreg).mp hw
  filter_upwards [fine_actions hreg hp.1.1 hq.1.1.1 h t,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨D,hD⟩ := trace_exists q a (t/n) n
  have h₀ := div_nonneg ht (Nat.cast_nonneg n)
  have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn'.ne')
  refine mem_iUnion.mpr ⟨D,⟨(hB.2 _ hreg).mpr ⟨q,hq,hl⟩,
    ((hc n D).2 _ hreg).mpr ⟨q,hq,hl,hD⟩⟩,?_⟩
  exact retain hs hf ha hx hy h₀ hp (trace_separated hp.1 hq.1.1 h ha hT h₀ he hn hD) hE

/-- Compare the avoiding event for one centre list with an unconditional
test and the probability of observing that list. -/
lemma per_list (h : MarkedClocks α P N β) (ha : 0 ≤ a) (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hfit : Fits a t c)
    (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E)
    (hF : Reads (missed v T a t W H A right c b) F)
    (hB : Reads (sees T A right c b) B) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    μ F ≤ μ B * μ E := by
  let g := stored N β
  let Q := P.map g
  let μ := Q.prod Q
  have hg : MeasurePreserving g P Q := ⟨Cell.stored_meas h,rfl⟩
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    hg.measurable.aemeasurable).mpr inferInstance
  have hs (n : ℕ) (i : Fin n → Finset ℤ) :=
    read_pattern (T := T) (A := A) (right := right) (c := c) (b := b) (a := a) (L := t/n) i
  choose C hc using hs
  let U (n : ℕ) := Alternate a (t/n) B E (C n)
  have hm (n : ℕ) : MeasurableSet (U n) :=
    alternate_meas _ _ hB.1 hE.1 fun i => (hc n i).1
  have hb : ∀ᶠ n : ℕ in atTop, (μ.prod Q) (U n) ≤ μ B * μ E := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact band_bound h ha hT (div_nonneg ht (Nat.cast_nonneg n))
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')) hfit hE hB (hc n)
  have hk : MeasurePreserving (Prod.map Prod.fst id) ((P.prod P).prod P) (P.prod P) :=
    measurePreserving_fst.prod (MeasurePreserving.id P)
  have hu : MeasurePreserving Prod.fst (μ.prod Q) μ := measurePreserving_fst
  have hP : MeasurePreserving Prod.fst ((P.prod P).prod P) (P.prod P) := measurePreserving_fst
  change μ F ≤ _
  rw [← hu.measure_preimage hF.1.nullMeasurableSet]
  refine patch_limit ((hg.prod hg).prod hg) _ (measurable_fst hF.1) U hm _ hb ?_
  have hq := half_quiet_ae h a.toNNReal
  filter_upwards [hk.quasiMeasurePreserving.ae (safe_pair_ae h),
    hP.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)),
    hP.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hq),
    Measure.quasiMeasurePreserving_snd.ae hq] with w hw hf hx hy h₀
  exact fine hw hf ha hx hy ht hT hE hF hB hc h₀

lemma observed_sum (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hT : a+t ≤ T)
    (hfit : Fits a t c) {U : (Fin m → ℤ) → Set AxisZ}
    (hu : ∀ b, Reads (sees T A right c b) (U b)) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    ∑' b, μ (U b) ≤ 1 := by
  have hg : MeasurePreserving (stored N β) P (P.map (stored N β)) := ⟨Cell.stored_meas h,rfl⟩
  have : IsProbabilityMeasure (P.map (stored N β)) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  intro Q μ
  refine le_trans (patch_tsum (hg.prod hg) univ MeasurableSet.univ U (fun i => (hu i).1)
    (fun _ => subset_univ _) ?_) (le_of_eq measure_univ)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hx hy i j hi hj
  obtain ⟨p,hp,hl⟩ := ((hu i).2 _ (hx.axis hy)).mp hi
  obtain ⟨q,hq,hk⟩ := ((hu j).2 _ (hx.axis hy)).mp hj
  funext k
  exact (hl k).symm.trans ((same_sites hp hq _ ((slab_on hp.1.1).mpr
    ⟨(hfit k).1,inner_band ha hT (hfit k).2⟩)).trans (hk k))

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
