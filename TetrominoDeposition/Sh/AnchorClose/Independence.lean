/- Le Chen. V.3. Local sections and disjoint time intervals. Book, Chapters 16 and 20.
Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : World Ω) {E : Set Cell.Copies}

def sectionMass (E : Set Cell.Copies) (X : AxisZ) :=
  D.μ.real {Y | (X,Y) ∈ E}

lemma sectionMass_meas (he : MeasurableSet E) : Measurable (sectionMass D E) :=
  (measurable_measure_prodMk_left (ν := D.μ) he).ennreal_toReal

lemma sectionMass_integral (he : MeasurableSet E) :
    (∫ X, sectionMass D E X ∂D.μ) = (D.μ.prod D.μ).real E := by
  have hi : Integrable (E.indicator (1 : Cell.Copies → ℝ)) (D.μ.prod D.μ) :=
    (integrable_const _).indicator he
  rw [← integral_indicator_one he,integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hh : MeasurableSet {Y | (X,Y) ∈ E} := he.preimage measurable_prodMk_left
  have heq : (fun Y => E.indicator (1 : Cell.Copies → ℝ) (X,Y)) =
      {Y | (X,Y) ∈ E}.indicator 1 := by
    funext Y
    by_cases h : (X,Y) ∈ E <;> simp [h]
  change sectionMass D E X = ∫ Y, E.indicator 1 (X,Y) ∂D.μ
  rw [heq,integral_indicator_one hh]
  rfl

lemma sectionMass_local {a b : ℝ} (he : PairLocal a b E) :
    (Diameter.Region.mk a b univ).Local (sectionMass D E) := by
  intro X Y hx hy hl
  rw [sectionMass,sectionMass,D.transport (he X hx).2.1,D.transport (he Y hy).2.1]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [D.support] with ω hω
  exact Iff.of_eq ((he _ hω.1).1.2 X Y hx hy hl)

lemma panel_indep {a t : ℝ} (ht : 0 < t) {J : Finset ℕ}
    {g : ↥J → AxisZ → ℝ} (hg : ∀ j, Measurable (g j))
    (hl : ∀ j, (Diameter.Region.mk (a+(j.val:ℝ)*t) (a+(j.val:ℝ)*t+t) univ).Local (g j)) :
    iIndepFun g D.μ := by
  let R (j : ↥J) := Diameter.Region.mk (a+(j.val:ℝ)*t) (a+(j.val:ℝ)*t+t) univ
  have hd (i j : ↥J) (h : i.val < j.val) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ ht) ?_ g hg hl
  intro i j hij
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h|h
  · exact Or.inl (hd _ _ h)
  · exact Or.inr (Or.inl (hd _ _ h))

end TetrominoDeposition.Sh.SquareClose
