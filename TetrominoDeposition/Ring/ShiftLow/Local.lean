/-
Le Chen. A common shortfall implies the local decreasing test at the centre. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Trace
public import TetrominoDeposition.Ring.ShiftLow.Band
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Confined Returns

private lemma centre_bound {L : ℕ} [NeZero L] {w : List (Letter L)} {z y q : ℤ}
    {W h : ℝ} {V : Set ℤ} (hf : Fits w) (hw : 0 ≤ W) (hb : lowBand w z W h)
    (hp : traceRing w z y q V) : (q:ℝ) ≤ h := by
  obtain ⟨zs,hwlk,_⟩ := hp
  have top : IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths w z)
      (run w 0 (z : ZMod L)) := by
    simpa only [Pi.zero_apply,zero_add] using paths_top hf 0 z
  have hc := hb z (by simpa using hw)
  exact (top.2 ⟨(zs,y,q),hwlk,rfl⟩).trans hc

lemma local_of_band {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]
    {s t : Time} {J : Set ℤ} {z : ℤ} {W h e η : ℝ}
    (hm : MarkedClocks α P N M) (hL : 3 ≤ L) (hst : s ≤ t)
    (hj : InjOn (fun x : ℤ => (x : ZMod L)) J) (hw : 0 ≤ W) (he : h ≤ e)
    (hb : η ≤ P.real {ω | lowBand (sliceWord L (N ω) (M ω) s t) z W h}) :
    localLow P α N M L s t z J e η := by
  let A := projected L J s t
  let X := fun ω => Cell.fieldOf (N ω) (M ω)
  have ht := localTest_meas L s t z J e
  refine ⟨localTest L s t z J e,ht,Cell.region_meas A ht,
    localTest_decreasing P α X A L s t z J e,
    fun n m hn => localTest_iff hn m hst hj z e, hb.trans ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [regular_ae hm.1] with ω hn
  intro hg
  apply (localTest_iff hn (M ω) hst hj z e).mpr
  intro y q V _ hp
  exact (centre_bound (window_fits hL _ _ _ _) hw hg hp).trans he

end TetrominoDeposition.Ring.Intervals
