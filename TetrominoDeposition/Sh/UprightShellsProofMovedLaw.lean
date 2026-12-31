/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapter 20. The clocks before a
moved origin. Adapted from Shells.HistoryJoin.Clocks and Sh.UprightSlabCostsProofWorld.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofMove

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

open Graphical (Time Counts Clocks regular)
open Cell (AxisZ RecordZ stored)
open Sh (full UprightPaths)

universe u

variable {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
  {R : Measure Ω'} [IsProbabilityMeasure R]

abbrev half (P : Measure Ω) (N : Ω → Counts) :=
  P.map (stored N (fun _ => full))

/-- Transfer the mark condition on the recovered flags. This equality
is measurable, even if regularity of the raw record is unavailable as a
measurable set. -/
lemma flags (hn : Clocks P N) :
    ∀ᵐ x ∂half P N, HistoryJoin.flag x = full := by
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  refine (ae_map_iff (Cell.stored_meas hm).aemeasurable
    (measurableSet_eq_fun HistoryJoin.flag_meas measurable_const)).mpr ?_
  filter_upwards [Graphical.regular_ae hn,HistoryJoin.unbounded hn] with w hr hu
  exact HistoryJoin.flag_store hr hu full

namespace Shift

variable (s : Shift.{u}) (I : Band)

/-- On a realization sampled with the axis law and known to be regular
almost surely, recover clocks on that same realization. The conclusion
therefore applies to each assigned axis as well as to an original copy. -/
lemma recover (paths : UprightPaths.{u}) (hn : Clocks P N) {Y : Ω' → AxisZ}
    (hy : MeasurePreserving Y R ((half P N).prod (half P N)))
    (hr : ∀ᵐ w ∂R, RegularAxis (Y w)) :
    Clocks R (s.counts I ∘ Y) ∧
    ∀ᵐ w ∂R, Graphical.good (s.counts I (Y w)) ∧
      Sh.Upright.Slab.Aligned (s.counts I (Y w)) (Y w) (origin I) := by
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have : IsProbabilityMeasure (half P N) := Cell.stored_prob hm
  let Z := fun w => (s.move I (Y w)).2
  have hz : MeasurePreserving Z R (half P N) :=
    measurePreserving_snd.comp ((s.law Ω P N hn I).comp hy)
  have hreg : ∀ᵐ w ∂R, ∃ (n : Counts) (b : Cell.Bits), regular n ∧
      Z w = Cell.storeField (Cell.fieldOf n b) := by
    filter_upwards [hr] with w hw
    obtain ⟨n,m,b,c,_,h,e⟩ := s.reg I (Y w) hw
    exact ⟨m,c,h,congrArg Prod.snd e⟩
  have ht : ∀ᵐ w ∂R, Trace (Z w) := by
    filter_upwards [hreg] with w hw
    obtain ⟨n,b,h,e⟩ := hw
    rw [e]
    exact trace_store h b
  have hc : Clocks R (total ∘ Z) := total_rate hm hz ht
  refine ⟨hc,?_⟩
  filter_upwards [hr,hreg,hz.quasiMeasurePreserving.ae (flags hn),
    (paths.search.2 Ω' R _ hc).1, HistoryJoin.unbounded hc] with w hw hreg' hf hg hu
  refine ⟨hg.1,?_⟩
  obtain ⟨n,b,h,e⟩ := hreg'
  have he : (s.move I (Y w)).2 = Cell.storeField (Cell.fieldOf (s.counts I (Y w)) full) := by
    have he := HistoryJoin.store_read h e hu
    rw [hf] at he
    exact he
  intro t ht' z
  refine Iff.trans ?_ (s.past I (Y w) hw t ht' z)
  simp only [Launch, ite_eq_right (not_lt.mpr ht'.le)]
  rw [he]
  rfl

end Shift
end TetrominoDeposition.Shells.Variables.BarSwap
