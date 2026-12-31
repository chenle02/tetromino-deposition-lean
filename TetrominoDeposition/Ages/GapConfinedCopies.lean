/-
Le Chen. Independent repetition of the same signed event on a common time slab. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedSites
public import TetrominoDeposition.Ages.GapConfinedReflect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t W b p : ℝ}

lemma all_fail (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hW : 1 ≤ W) (b : ℝ) (n : ℕ) (pos : Bool) :
    X.law.real (⋂ i : Fin n, (trial X a t W b pos (center W i))ᶜ) =
      (1-X.law.real (X.boxReward 0 t W b pos))^n := by
  let A := fun i : Fin n => sites (X.physical a) (X.physical t) (center W i) W
  have hf := h.2.2.2.2.2 X.α Ω X.law X.N X.B X.clocks
  obtain ⟨hm,hi⟩ := hf.2.1 (Fin n) A (sites_disjoint hW _ _)
  have he : X.law (⋂ i : Fin n, (trial X a t W b pos (center W i))ᶜ) =
      ∏ i : Fin n, X.law (trial X a t W b pos (center W i))ᶜ := by
    apply hi.meas_iInter
    exact fun i => ⟨_,(accept_meas X a t W b pos (center W i)).compl,rfl⟩
  have hc (i : Fin n) : X.law.real (trial X a t W b pos (center W i))ᶜ =
      1-X.law.real (X.boxReward 0 t W b pos) := by
    have htrial : MeasurableSet (trial X a t W b pos (center W i)) :=
      ((hm i).comp hf.1) (accept_meas X a t W b pos (center W i))
    rw [probReal_compl_eq_one_sub htrial,trial_law hk ha ht]
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma signed_lower (hp : p ≤ X.law.real
    (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false)) (pos : Bool) :
    p/2 ≤ X.law.real (X.boxReward 0 t W b pos) := by
  have hu := hp.trans (measureReal_union_le _ _)
  have he := X.boxReward_reflect 0 t W b
  cases pos <;> linarith

end Confined

end TetrominoDeposition.Ages.Diagram
