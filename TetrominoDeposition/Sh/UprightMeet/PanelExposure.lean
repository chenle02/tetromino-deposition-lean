/-
Le Chen. T:sh-order, I10i V.2. Integrate over the observed panel starts. Book, Chapter
20. Adapts Shells.Selected.PanelExposure.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelAxis
public import TetrominoDeposition.Sh.UprightMeet.PanelMiss
public import TetrominoDeposition.Sh.UprightMeet.InspectFront
public import TetrominoDeposition.Shells.Selected.PanelTest

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical (Counts Clocks)
open Cell (AxisZ)
open Shells
open Shells.Selected (front panelTest panel_fits)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : ℕ} {v w d a T r K : ℝ}
  {site : Fin m → ℤ} {offer : Fin m → ℝ} {right : Bool}

lemma panel_exposure (hN : Clocks P N) (he : Winners.{u}) (hr : 0 < r)
    (hT : 0 < T) (ha : 0 ≤ a) (hu : a+n*r ≤ T) (hm : 0 < m) (hK : 0 ≤ K)
    (h : ∀ b : Fin n → ℤ, ∀ E : Set AxisZ,
      Reads (fun X => ∃ p, Passes v a (n*r) (panelTest a r w d b) X p) E →
        let Q := P.map (Cell.stored N (fun _ => full))
        (Q.prod Q).real E ≤ K) :
    let f := Cell.stored N (fun _ => full)
    (P.prod P).real {ω | Miss v T a r n w d site offer right (Prod.map f f ω)} ≤ K := by
  intro f
  let Q := P.map f
  let _ : IsProbabilityMeasure Q := axis_prob hN
  let μ := Q.prod Q
  obtain ⟨A,hA,hd,hq⟩ := observed_front ha hr hu site offer right
  obtain ⟨E,F,hF,hb⟩ := (he Ω P N hN).2 v T hT m hm site offer right a (n*r) ha
    (mul_nonneg (Nat.cast_nonneg _) hr.le) hu (Fin n → ℤ) (panelTest a r w d)
    (panel_fits hr a w d)
  have hs (b : Fin n → ℤ) : μ (E b) ≤ ENNReal.ofReal K :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hK).mpr (h b _ (hF b).1)
  have hp : (∑' b, μ (A b) * μ (E b)) ≤ ENNReal.ofReal K := by
    refine (tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (hs b)
      (show 0 ≤ μ (A b) from bot_le))).trans ?_
    rw [ENNReal.tsum_mul_right,← measure_iUnion hd (fun b => (hA b).1)]
    exact mul_le_of_le_one_left bot_le prob_le_one
  have hmapped (U : Set AxisZ) : (P.prod P) (Prod.map f f ⁻¹' U) ≤ μ U := by
    rw [show μ = (P.prod P).map (Prod.map f f) from axis_law hN]
    exact Measure.le_map_apply ((axis_meas hN).prodMap (axis_meas hN)).aemeasurable _
  apply ENNReal.toReal_le_of_le_ofReal hK
  refine le_trans ?_ ((hb A hA hd).trans hp)
  refine le_trans (measure_mono_ae ?_) (hmapped _)
  filter_upwards [axis_support hN] with ω hω hh
  obtain ⟨q,p,h₁,h₂,h₃,h₄,h₅⟩ := hh
  let b := fun i : Fin n => q.site (front a r i)
  exact mem_iUnion.mpr ⟨b,hq _ hω.1 q h₁,((hF b).2.2 _ hω.1).mpr
    ⟨q,p,h₁,⟨h₂,h₄,h₅⟩,h₃⟩⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
