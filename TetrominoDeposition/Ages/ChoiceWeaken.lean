/-
Le Chen. Changing common constants in the two path choices and steering. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Horizon

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {c C u r D w k K : ℝ} {Z : Ω → ℤ}

lemma GoodStart.weaken (h : X.GoodStart c C u r D w Z) (hk : k ≤ c)
    (hp : 0 ≤ C) (hK : C ≤ K) : X.GoodStart k K u r D w Z := by
  refine ⟨h.1,h.2.1,fun z hz => (h.2.2 z hz).trans ?_⟩
  exact mul_le_mul hK (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk)
    (zero_le_one.trans hz))) (Real.exp_pos _).le (hp.trans hK)

lemma TwoStarts.weaken (h : X.TwoStarts c C u r D w) (hw : 0 ≤ w) (hk : k ≤ c)
    (hp : 0 ≤ C) (hK : C ≤ K) : X.TwoStarts k K u r D w := by
  obtain ⟨L,R,hL,hR,ho,hl,hu,hx,hy⟩ := h
  exact ⟨L,R,hL,hR,ho,(mul_le_mul_of_nonneg_right hk hw).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hK hw),hx.weaken hk hp hK,hy.weaken hk hp hK⟩

lemma Steering.weaken (h : X.Steering C u r D w) (hr : 0 ≤ r) (hd : 0 ≤ D) (hK : C ≤ K) :
    X.Steering K u r D w := by
  obtain ⟨t,ht,a,ha,hx⟩ := h
  refine ⟨t,⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hK (add_nonneg hr hd))⟩,
    a,ha,fun x h' => (hx x h').trans (measureReal_mono ?_)⟩
  rintro ω ⟨q,hq,he⟩
  exact ⟨q,hq,(sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hK hd)).trans he⟩

end Diagram

end TetrominoDeposition.Ages
