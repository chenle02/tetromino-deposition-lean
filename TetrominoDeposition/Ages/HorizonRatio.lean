/-
Le Chen. Deterministic scale estimates at one fixed horizon and multiplier. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WidthOrder
public import TetrominoDeposition.Ages.EnvelopeBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C γ M u cap p r θ T K : ℝ}

lemma localWidth_ratio (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hK : 1 ≤ K)
    (hr : r ∈ Icc 1 T) (hp : p ∈ Icc 1 r) :
    let R := X.localWidth u θ cap T K r / X.localWidth u θ cap T K p
    (r/p)^θ ≤ R ∧ R ≤ r/p := by
  have hD := budget_pos (θ := θ) hs hu hK hr
  have hE := budget_pos (θ := θ) hs hu hK (show p ∈ Icc 1 T from ⟨hp.1,hp.2.trans hr.2⟩)
  have hle := (budget_ratio_bounds hs hu hK hp.1 hp.2 hr.2 hθ.1 hθ.2).2
  have hw := width_order hv hc u (zero_lt_one.trans_le hr.1)
    (zero_lt_one.trans_le hp.1) hD hE hle
  rw [budget_ratio hs hu hK hp.1 hp.2 hr.2] at hw
  exact hw

lemma local_scales (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (hc : 0 < cap) (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) :
    let D := X.budget u θ T K r
    let h := X.localSlope u θ cap T K r
    let w := X.localWidth u θ cap T K r
    1 ≤ D ∧ 0 < h ∧ IsGreatest (X.feasible u cap r D) h ∧
      (h < cap → r * X.curvature u h = D) ∧ 0 < w ∧ w ≤ (1+1/cap)*(r+D) := by
  have hD := budget_pos (θ := θ) hs hu hK hr
  have hD' := (le_add_of_nonneg_right (X.fluct_nonneg r u)).trans
    (le_budget (θ := θ) hs hu hK hr)
  have hr' := zero_lt_one.trans_le hr.1
  have hh := cutoff_pos hv hc hr' hD u
  exact ⟨hD',hh,cutoff_greatest hv hc hr' hD u,cutoff_tight hv hc hr' hD,
    div_pos hD hh,cutoff_size hv hc hr' hD u⟩

end Diagram

end TetrominoDeposition.Ages
