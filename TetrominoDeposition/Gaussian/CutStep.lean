/-
Le Chen. Compare two consecutive grid cuts by the block estimate. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutOffsets

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n d : ℕ} {K τ : ℝ} {D : ℝ≥0} {I L R : Finset ℤ} {x : ℤ}

/-- The numerical estimate from G3 after writing d = ml and using
Fubini on the independent displacement. -/
def cutBound (μ : Law) (D : ℝ≥0) (n d : ℕ) (τ K : ℝ) : Prop :=
  ∀ J : Finset ℤ, J.Nonempty → J ⊆ Finset.Icc (-4*(n:ℤ)) 0 →
    ∀ (g : ℤ → ℝ) (c : ℝ), |profileBid μ n d τ J g c -
      ∫ z, normalBid μ n τ J g (c,z) ∂gaussianReal 0 (d*D)| ≤ K

lemma cut_step (hp : ProfileInput μ) (hw : Walk ν D)
    (hb : cutBound μ D n d τ K) (ht : 0 < τ) (hd : 1 ≤ d) (hI : I.Nonempty)
    (hL : L.Nonempty) (hR : R.Nonempty) (he : I = L ∪ R) (hdis : Disjoint L R)
    (hl : ∀ i ∈ L, i ≤ x) (hr : ∀ i ∈ R, x+d ≤ i)
    (hs : pastSites L x ⊆ Finset.Icc (-4*(n:ℤ)) 0) (f : ℤ → ℝ) :
    |cutMean μ ν n τ I f (x+d) - cutMean μ ν n τ I f x| ≤ K := by
  let c := tailBid n τ R f (x+d)
  let z := fun Y : Profile ℝ => Y (x+d) - Y x
  let J := pastSites L x
  let g := fun j => f (x+j)
  let A := profileBid μ n d τ J g
  let B := normalBid μ n τ J g
  have h := cut_offsets hp ht hd hI hL hR he hdis hl hr n f
  have ea : (fun Y => ∫ X, cutScore n τ I f (x+d) (X,Y) ∂μ) =
      fun Y => A (c Y) := funext fun Y => (h Y).1
  have eb : (fun Y => ∫ X, cutScore n τ I f x (X,Y) ∂μ) =
      fun Y => B (c Y,z Y) := funext fun Y => (h Y).2
  have hi := cutScore_integrable hp hw ht hI n f
  have ha := (hi (x+d)).integral_prod_right
  have hb' := (hi x).integral_prod_right
  rw [ea] at ha
  rw [eb] at hb'
  obtain ⟨hm,hi'⟩ := tailBid_indep hw n τ R f x d
  have e := tail_average (walk_segment_law hw x d) hm hi' A B
    (blockMean_strong μ n τ J g) ha hb' (hb J (hL.image _) hs g)
  unfold cutMean
  rw [integral_prod_symm _ (hi (x+d)), integral_prod_symm _ (hi x),ea,eb]
  exact e

end TetrominoDeposition.Gaussian
