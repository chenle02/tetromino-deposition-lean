/-
Le Chen. Integrate the uniform fresh test bound over the observed panel starts. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.InspectFront
public import TetrominoDeposition.Shells.Selected.PanelTest
public import TetrominoDeposition.Shells.Selected.Exposure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (Data)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {m n : ℕ}
  {w d a T r K : ℝ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {right : Bool}

lemma panel_exposure (he : Exposure D.μ D.v) (hr : 0 < r) (hn : 0 < n)
    (hT : 0 < T) (ha : 0 ≤ a) (hu : a+n*r ≤ T) (hm : 0 < m) (hK : 0 ≤ K)
    (h : ∀ b : Fin n → ℤ, ∀ E : Set AxisZ,
      Reads (fun X => ∃ p, (panelTest a r w d b).passes D.v a (n*r) X p) E →
        D.μ.real E ≤ K) :
    D.law.real {ω | Miss D.v T a r n w d site offer right (D.read ω)} ≤ K := by
  obtain ⟨A,hA,hd,hq⟩ := observed_front D hT ha hr hn hu hm site offer right
  obtain ⟨E,F,hF,hb⟩ := he T hT m hm site offer right a (n*r) ha
    (mul_nonneg (Nat.cast_nonneg _) hr.le) hu (Fin n → ℤ) (panelTest a r w d)
    (panel_fits hr a w d)
  have hs (b : Fin n → ℤ) : D.μ (E b) ≤ ENNReal.ofReal K :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hK).mpr (h b _ (hF b).1)
  have hp : (∑' b, D.μ (A b) * D.μ (E b)) ≤ ENNReal.ofReal K := by
    refine (tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (hs b)
      (show 0 ≤ D.μ (A b) from bot_le))).trans ?_
    rw [ENNReal.tsum_mul_right,← measure_iUnion hd (fun b => (hA b).1)]
    exact mul_le_of_le_one_left bot_le prob_le_one
  apply ENNReal.toReal_le_of_le_ofReal hK
  refine le_trans ?_ ((hb A hA hd).trans hp)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [D.support,hq] with ω hω hx hh
  obtain ⟨q,p,h₁,h₂,h₃,h₄,h₅⟩ := hh
  let b := fun i : Fin n => q.site (front a r i)
  exact mem_iUnion.mpr ⟨b,hx q h₁,((hF b).2.2 (D.read ω) hω.1).mpr
    ⟨q,p,h₁,⟨h₂,h₄,h₅⟩,h₃⟩⟩

end TetrominoDeposition.Shells.Selected
