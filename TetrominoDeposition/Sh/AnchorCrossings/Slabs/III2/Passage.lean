/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofPassage.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Shells.Tilted.Passage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

open Anchor (pre)

/-- Keep the mark process in the signature of the resampled films.
The square always enables both moves. -/
def panelExcess {Ω : Type*} (N : Ω → Counts) (_M : Ω → Cell.Bits) (v : ℝ → ℝ) (h : ℝ)
    (t : Time) (ω : Ω) : ℝ := field N t h 0 ω - (t:ℝ)*v 0

lemma field_int {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (t : Time) (h : ℝ) (i : ℤ) :
    Integrable (field N t h i) P := by
  obtain ⟨_,hg⟩ := anchorSpeeds.{u}
  exact (hg Ω P N hn).2.1 t h i

/-- On a window ending at age zero the other half of the record is immaterial. -/
lemma negative_panel {X Y : AxisZ} (he : X.2 = Y.2) {t : Time} {p : History}
    (hp : p.Across X none (pre t) (pre 0)) : p.Across Y none (pre t) (pre 0) := by
  refine Diameter.splice_persist hp ?_
  intro u _ hu z
  have h : u ≤ 0 := by
    have h := HistoryJoin.time_mono hu
    simpa [time,after,pre,before] using h
  simp only [Launch,ite_eq_right (not_lt.mpr h),he]

lemma excess_greatest (paths : Facts.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks 1 P N M) (v : ℝ → ℝ) :
    ∀ᵐ w ∂P.prod P, ∀ (t : Time) (h : ℝ),
      IsGreatest ((fun q : History => h*q.displacement - cost (v 0) q) ''
          {q | FromZero t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q})
        (panelExcess N M v h t w.2) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    ((Cell.search_event hm.1).and (Plane.true_flags hm))] with w hw t h
  let X := Prod.map (Cell.stored N M) (Cell.stored N M) w
  have hx : X.2 = (Anchor.axis (N w.2)).2 := by
    simp only [X,Prod.map,Cell.stored,Cell.clocksOf,comp_apply,hw.2,Anchor.axis]
  have he (p : History) : FromZero t X p ↔
      path (N w.2) (pre t) (pre 0) p ∧ p.start = 0 := by
    simp only [FromZero,Diameter.panel,path,Anchor.path,pre,NNReal.coe_zero,neg_zero,neg_add_cancel]
    have h₀ : pre 0 = before 0 := by simp [pre]
    rw [← h₀]
    exact and_congr_left fun _ => ⟨negative_panel (t:=t) (p:=p) hx,negative_panel (t:=t) (p:=p) hx.symm⟩
  have hg := greatest paths hw.1.1 t 0 h
  have hadd (p : History) (hp : FromZero t X p) :
      h*p.displacement - cost (v 0) p = tilted h p - (t:ℝ)*v 0 := by
    rw [cost,Diameter.panel_duration hp.1,tilted,History.displacement,Int.cast_sub]
    ring
  constructor
  · obtain ⟨q,hq,hs,hg⟩ := hg.1
    have hu := (he q).mpr ⟨hq,hs⟩
    exact ⟨q,hu,(hadd q hu).trans (congrArg (· - (t:ℝ)*v 0) hg)⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hp,hs⟩ := (he q).mp hq
    exact (hadd q hq).trans_le (sub_le_sub_right (hg.2 ⟨q,hp,hs,rfl⟩) _)

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
