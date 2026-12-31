/-
Le Chen. S6 insertion. Existence of an ordered coupling in finite dimension. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeMix
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

/-- A finite ordered coupling lives on the subtype of ordered pairs. -/
lemma cube_finite {X : Type} [Preorder X] [OrderBot X] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set X, IsUpperSet A → μ A ≤ ν A) :
    ∃ π : Measure (CubeOrdered X), IsProbabilityMeasure π ∧
      π.map (fun w => w.val.1) = μ ∧ π.map (fun w => w.val.2) = ν := by
  classical
  obtain ⟨ι,_,w,z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp (cube_hull h)
  have hz' : ∀ i, ∃ c, cubeAtom c = z i := hz
  choose p hp using hz'
  have ez : z = cubeAtom ∘ p := funext fun i => (hp i).symm
  rw [ez] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_sum, Prod.smul_fst, comp_apply, cubeAtom] at h₁
  simp only [Prod.snd_sum, Prod.smul_snd, comp_apply, cubeAtom] at h₂
  exact ⟨cubeMix w p, cube_mix_prob hw hs p,
    cube_marginal hw p (fun w => w.val.1) (measurable_of_countable _) h₁,
    cube_marginal hw p (fun w => w.val.2) (measurable_of_countable _) h₂⟩

end TetrominoDeposition.Shells.Insertion
