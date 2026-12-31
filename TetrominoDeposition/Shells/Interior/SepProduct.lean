/-
Le Chen. Average the second field, allowing exceptional first records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.Joint

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Copies)
open Diameter (Data joint_product)
open MeasureTheory

lemma sep_product {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    {A : Set Copies} {E : Set AxisZ} {b : ℝ} (ha : MeasurableSet A) (he : MeasurableSet E)
    (hb : 0 ≤ b) (hs : ∀ X, RegularAxis X → X ∉ E → D.μ.real {Y | (X,Y) ∈ A} ≤ b) :
    (D.μ.prod D.μ).real A ≤ D.μ.real E + b := by
  let F := {X | b < D.μ.real {Y | (X,Y) ∈ A}}
  have hf : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left ha).ennreal_toReal
  have hm : D.μ.real F ≤ D.μ.real E := by
    rw [D.transport hf,D.transport he]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hx hω
    exact by_contra fun h => (not_lt.mpr (hs _ hx.1 h)) hω
  have hc : (D.μ.prod D.μ).real (A ∩ (Fᶜ ×ˢ univ)) ≤ b := by
    refine joint_product (ha.inter (hf.compl.prod MeasurableSet.univ)) hb ?_ _
    intro X
    by_cases hh : X ∈ F
    · simpa [hh] using hb
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (not_lt.mp hh)
    exact fun _ h => h.1
  have hu : (D.μ.prod D.μ).real (F ×ˢ univ) ≤ D.μ.real E := by
    rwa [measureReal_prod_prod,probReal_univ,mul_one]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hu hc))
  exact fun z hz => (em (z.1 ∈ F)).elim (fun h => .inl ⟨h,trivial⟩)
    (fun h => .inr ⟨hz,h,trivial⟩)

end TetrominoDeposition.Shells.Interior
