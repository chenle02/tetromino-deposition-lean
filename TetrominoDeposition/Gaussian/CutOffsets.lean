/-
Le Chen. Read the two cuts as one block with a common right offset. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.RelativeMean
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {τ : ℝ} {I L R : Finset ℤ} {x : ℤ} {d : ℕ}

def profileBid (μ : Law) (n d : ℕ) (τ : ℝ) (J : Finset ℤ) (g : ℤ → ℝ) (c : ℝ) :=
  ∫ X : Profile ℝ, blockOffer n τ J g c X (X d) ∂μ

def normalBid (μ : Law) (n : ℕ) (τ : ℝ) (J : Finset ℤ) (g : ℤ → ℝ) (p : ℝ × ℝ) :=
  ∫ X : Profile ℝ, blockOffer n τ J g p.1 X p.2 ∂μ

lemma cut_offsets (hp : ProfileInput μ) (ht : 0 < τ) (hd : 1 ≤ d) (hI : I.Nonempty)
    (hL : L.Nonempty) (hR : R.Nonempty) (he : I = L ∪ R) (hdis : Disjoint L R)
    (hl : ∀ i ∈ L, i ≤ x) (hr : ∀ i ∈ R, x+d ≤ i)
    (n : ℕ) (f : ℤ → ℝ) (Y : Profile ℝ) :
    let c := tailBid n τ R f (x+d) Y
    let J := pastSites L x
    let g := fun j => f (x+j)
    (∫ X, cutScore n τ I f (x+d) (X,Y) ∂μ) = profileBid μ n d τ J g c ∧
    (∫ X, cutScore n τ I f x (X,Y) ∂μ) = normalBid μ n τ J g (c,Y (x+d) - Y x) := by
  intro c J g
  have hJ : J.Nonempty := hL.image _
  let F := blockOffer n τ J g c
  have hx (X : Profile ℝ) : cutScore n τ I f (x+d) (X,Y) =
      X x / Real.sqrt n + F (relative x X) (relative x X d) := by
    refine cut_split he hdis hI hR ht n f x (x+d) X Y (joined (x+d) X Y) _ ?_ ?_
    · intro i hi
      exact ite_eq_left (show i ≤ x+d by have := hl i hi; omega)
    intro i hi
    have hy := hr i hi
    simp only [joined,relative,future,max_eq_right hy]
    split
    · rename_i h
      rw [le_antisymm h hy]
      ring
    · ring
  have hy (X : Profile ℝ) : cutScore n τ I f x (X,Y) =
      X x / Real.sqrt n + F (relative x X) (Y (x+d) - Y x) := by
    refine cut_split he hdis hI hR ht n f x (x+d) X Y (joined x X Y) _ ?_ ?_
    · exact fun i hi => ite_eq_left (hl i hi)
    intro i hi
    have h := hr i hi
    simp only [joined,ite_eq_right (show ¬ i ≤ x by omega),future,max_eq_right h]
    ring
  have hi (i : ℤ) := (hp.2.1 i).1
  constructor
  · simp_rw [hx]
    exact relative_mean hp n x (g := fun X => F X (X d))
      (block_integrable ht hJ g c id (fun X => X d)
        measurable_id (measurable_pi_apply (d:ℤ)) hi (hi d))
  simp_rw [hy]
  exact relative_mean hp n x (g := fun X => F X (Y (x+d) - Y x))
    (block_integrable ht hJ g c id (fun _ => Y (x+d) - Y x)
      measurable_id measurable_const hi (integrable_const _))

end TetrominoDeposition.Gaussian
