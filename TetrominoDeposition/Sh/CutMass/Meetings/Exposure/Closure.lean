/- Le Chen. V.1. Sum the disjoint observations and recover the original clocks. Book,
Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Sample
public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Limit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

open Exposure

theorem panelExposure : PanelExposure.{u} := by
  intro T _ A right m _ a r v W H hr ha hu _ Ω _ P _ N hn K hK hf
  have hm : MarkedClocks 1 P N (fun _ => full) :=
    Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl))
  let Q := P.map (stored N (fun _ => full))
  let μ := Q.prod Q
  obtain ⟨X,hX,hgood⟩ := sample hm T hu
  let c : Fin m → Layer := cuts T a r
  have hfit : Fits (a+T) (m*r) c := cuts_fit hr
  have ha' : 0 ≤ a + T := by linarith
  have ht : 0 ≤ (m:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hu' : a+T+m*r ≤ (T:ℝ) := by linarith
  choose E hE using fun b : Fin m → ℤ => read_test (v:=v) (a:=a+T) (t:=m*r)
    (W:=W) (H:=H) (c:=c) (b:=b)
  choose F hF using fun b : Fin m → ℤ => read_missed (v:=v) (W:=W) (H:=H)
    (A:=A) (right:=right) (c:=c) (b:=b) ha' hu'
  choose B hB using fun b : Fin m → ℤ => read_sees (T:=(T:ℝ)) (A:=A)
    (right:=right) (c:=c) (b:=b)
  have prod (D : Set Ω) : (P.prod P) (univ ×ˢ D) = P D := by
    rw [Measure.prod_prod,measure_univ,one_mul]
  have he (b : Fin m → ℤ) : μ (E b) ≤ ENNReal.ofReal K := by
    have hl : μ (E b) ≤ P {ω | ∃ p, Meetings.Test v a r W H b (N ω) p} := by
      change (Q.prod Q) (E b) ≤ _
      rw [← hX.measure_preimage (hE b).1.nullMeasurableSet]
      refine le_trans (measure_mono_ae ?_) (prod _).le
      filter_upwards [hgood] with w hw hw'
      obtain ⟨p,hp⟩ := ((hE b).2 _ hw.1).mp hw'
      exact ⟨mem_univ _,lower_test hw.2.1 ha hu hr hw.2.2 hp⟩
    exact hl.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hK).mpr (hf b))
  have hb : μ (⋃ b, F b) ≤ ENNReal.ofReal K := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun b =>
      (per_list hm ha' ht hu' hfit (hE b) (hF b) (hB b)).trans
        (mul_le_mul_of_nonneg_left (he b) (show 0 ≤ μ (B b) from bot_le))).trans ?_)
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left bot_le (observed_sum hm ha' hu' hfit hB)
  apply ENNReal.toReal_le_of_le_ofReal hK
  refine (prod _).ge.trans (le_trans ?_ hb)
  change _ ≤ (Q.prod Q) (⋃ b, F b)
  rw [← hX.measure_preimage (MeasurableSet.iUnion fun b => (hF b).1).nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [hgood] with w hw hw'
  obtain ⟨b,hb'⟩ := raise_avoid hw.2.1 ha hu hw.2.2 hw'.2
  exact mem_iUnion.mpr ⟨b,((hF b).2 _ hw.1).mpr hb'⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
