/-
Le Chen. S6 insertion. Finite marginals as a convex combination of ordered pairs. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

abbrev CubeOrdered (X : Type) [Preorder X] := {w : X × X // w.1 ≤ w.2}

abbrev CubeVectors (X : Type) := (X → ℝ) × (X → ℝ)

variable {X : Type} [Preorder X] [Fintype X] [DecidableEq X]

def cubeAtom (w : CubeOrdered X) : CubeVectors X :=
  (Pi.single w.val.1 1,Pi.single w.val.2 1)

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def cubeMass (μ : Measure X) (x : X) := μ.real {x}

omit [Preorder X] in
private lemma cube_eval (f : CubeVectors X →L[ℝ] ℝ) :
    f (cubeMass μ,cubeMass ν) =
      (∫ x, f (Pi.single x 1,0) ∂μ) + (∫ y, f (0,Pi.single y 1) ∂ν) := by
  have he : (cubeMass μ,cubeMass ν) =
      (∑ x : X, μ.real {x} • ((Pi.single x 1,0) : CubeVectors X)) +
      (∑ y : X, ν.real {y} • ((0,Pi.single y 1) : CubeVectors X)) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply,cubeMass]
    · funext i
      simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply,cubeMass]
  rw [he,map_add,map_sum,map_sum,integral_fintype .of_finite,integral_fintype .of_finite]
  simp only [map_smul]

/-- Both marginal vectors lie together in the convex hull of ordered
pairs of unit masses. -/
lemma cube_hull [OrderBot X] (h : ∀ A : Set X, IsUpperSet A → μ A ≤ ν A) :
    (cubeMass μ,cubeMass ν) ∈ convexHull ℝ (range (cubeAtom (X := X))) := by
  classical
  have hf := Set.finite_range (cubeAtom (X := X))
  by_contra hn
  obtain ⟨f,u,hu,hlt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hf.isCompact_convexHull ℝ).isClosed hn
  apply hlt.not_ge
  rw [cube_eval]
  refine cube_dual h _ _ _ ?_
  intro x y hxy
  rw [← map_add]
  have he : ((Pi.single x 1,0) : CubeVectors X) + (0,Pi.single y 1) =
      cubeAtom ⟨(x,y),hxy⟩ := by simp [cubeAtom]
  rw [he]
  exact (hu _ (subset_convexHull ℝ _ (mem_range_self _))).le

end TetrominoDeposition.Shells.Insertion
