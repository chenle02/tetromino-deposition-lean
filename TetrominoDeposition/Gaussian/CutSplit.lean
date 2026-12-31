/-
Le Chen. Collapse all right offers to one offset and recenter the left sites. Book, Chapter
16. The comparison follows sections 32 and 38 of the all-sticky draft directed by James
Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutEnds
public import TetrominoDeposition.Gaussian.BlockTarget
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def pastSites (L : Finset ℤ) (x : ℤ) := L.image (fun i => i-x)

def relative (x : ℤ) (X : Profile ℝ) (i : ℤ) := X (x+i) - X x

def future (y : ℤ) (Y : Profile ℝ) (i : ℤ) := Y (max y i) - Y y

def tailBid (n : ℕ) (τ : ℝ) (R : Finset ℤ) (f : ℤ → ℝ) (y : ℤ) (Y : Profile ℝ) :=
  smoothScore n τ R f (future y Y)

variable {I L R : Finset ℤ} {τ : ℝ}

/-- The reference height is common to both cuts. The right scores
differ only by the displacement z through the intervening block. -/
lemma cut_split (he : I = L ∪ R) (hd : Disjoint L R) (hI : I.Nonempty) (hR : R.Nonempty)
    (ht : 0 < τ) (n : ℕ) (f : ℤ → ℝ) (x y : ℤ) (X Y W : Profile ℝ) (z : ℝ)
    (hl : ∀ i ∈ L, W i = X i) (hr : ∀ i ∈ R, W i = X x + z + future y Y i) :
    smoothScore n τ I f W = X x / Real.sqrt n +
      blockOffer n τ (pastSites L x) (fun j => f (x+j)) (tailBid n τ R f y Y)
        (relative x X) z := by
  let s := Real.sqrt n
  let u := fun i => (W i - X x) / s + f i
  have h : smoothScore n τ I f W = X x / s + smooth I τ u := by
    rw [← smooth_add hI ht]
    refine smooth_congr fun i hi => ?_
    unfold u s
    ring
  have ha : (∑ i ∈ L, Real.exp (u i / τ)) =
      ∑ j ∈ pastSites L x, Real.exp ((relative x X j / s + f (x+j)) / τ) := by
    rw [pastSites,Finset.sum_image (by intro i _ j _ hij; exact sub_left_injective hij)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [u,hl i hi,relative,add_sub_cancel]
  have hb : (∑ i ∈ R, Real.exp (u i / τ)) =
      Real.exp ((z / s + tailBid n τ R f y Y) / τ) := by
    let v := fun i => future y Y i / s + f i
    have hh : z / s + tailBid n τ R f y Y =
        smooth R τ (fun i => z / s + v i) := (smooth_add hR ht v (z / s)).symm
    rw [hh,smooth,mul_div_cancel_left₀ _ ht.ne',Real.exp_log (sum_exp_pos hR _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold u v
    rw [hr i hi]
    ring_nf
  rw [h,he,smooth,Finset.sum_union hd,ha,hb]
  rfl

end TetrominoDeposition.Gaussian
