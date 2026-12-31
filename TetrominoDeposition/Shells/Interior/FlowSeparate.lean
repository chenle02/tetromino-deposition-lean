/-
Le Chen. Separation from the coordinate capacity inequalities. Book, Chapter 16.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

variable {ι : Type} [Fintype ι]

lemma flow_separate {A : Set (ι → ℝ)} (hf : A.Finite)
    (hd : Disjoint (Iic (1 : ι → ℝ)) (convexHull ℝ A)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) < 1 ∧
      ∀ x ∈ A, 1 ≤ ∑ i, x i * w i := by
  classical
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic (convex_convexHull ℝ _) (hf.isCompact_convexHull ℝ) hd
  let c := fun i : ι => f (Pi.single i 1)
  have eq (x : ι → ℝ) : (∑ i, x i * c i) = f x := by
    have ex : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    simp only [c,← smul_eq_mul,← map_smul,← map_sum,ex]
  have hu0 : 0 < u := by
    simpa using hu 0 (show (0 : ι → ℝ) ≤ 1 from fun _ => zero_le_one)
  have hc (i : ι) : 0 ≤ c i := by
    by_contra! hneg
    have hi : (u / c i) • (Pi.single i 1 : ι → ℝ) ∈ Iic (1 : ι → ℝ) := by
      intro j
      simp only [Pi.smul_apply,Pi.single_apply,Pi.one_apply,smul_eq_mul]
      split
      · simpa using (div_neg_of_pos_of_neg hu0 hneg).le.trans zero_le_one
      · simp
    have hlt := hu _ hi
    rw [map_smul,smul_eq_mul,show f (Pi.single i 1) = c i from rfl,
      div_mul_cancel₀ _ hneg.ne] at hlt
    exact lt_irrefl _ hlt
  have hv0 := hu0.trans huv
  refine ⟨fun i => c i / v,fun i => div_nonneg (hc i) hv0.le,?_,?_⟩
  · rw [← Finset.sum_div,div_lt_one hv0]
    have hlt := (hu 1 (mem_Iic.mpr le_rfl)).trans huv
    rw [← eq] at hlt
    simpa using hlt
  · intro x hx
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,one_le_div hv0,eq]
    exact (hv _ (subset_convexHull ℝ A hx)).le

end TetrominoDeposition.Shells.Interior
