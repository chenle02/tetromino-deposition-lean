/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Visit
public import TetrominoDeposition.Sh.AnchorCylinder.Discard
public import TetrominoDeposition.Shells.Interior.WeightGreedy

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

variable {m f : Counts} {s t u : Layer} {K w : ℝ}

def sites (n : Counts) (s t u : Layer) (a b h : ℝ) (I : Set ℤ) (L R : Weights) : Set ℤ :=
  {x | ∃ p, Eligible n s t a b h I L R p ∧ p.site u = x}

/-- A midpoint has at least half a unit on undiscarded pairs. Two
separated midpoints cannot charge the same undiscarded pair.
Compare Shells.Interior.weighted_cover. -/
lemma charge (hw : ∀ i, 0 ≤ wt L R i) (hm : (∑ i, wt L R i) ≤ K*K)
    (D : Index L R → Prop) (he : (∑ i, if D i then wt L R i else 0) < 1/2)
    (hc : ∀ i, ¬ D i → ∀ p q, Eligible n s t a b h I L R p →
      Eligible n s t a b h I L R q → both L R p i → both L R q i →
      |(p.site u:ℝ)-q.site u| ≤ w) :
    Interior.Covered ⌈2*K*K⌉₊ (2*w) (sites n s t u a b h I L R) := by
  let P := fun (x : ℤ) i => ¬ D i ∧
    ∃ p, Eligible n s t a b h I L R p ∧ p.site u = x ∧ both L R p i
  refine Interior.weight_greedy _ _ P _ (wt L R) hw ?_ ?_ ?_
  · linarith only [hm,Nat.le_ceil (2*K*K)]
  · rintro x ⟨p,hp,rfl⟩
    have h₁ : (∑ i, if both L R p i then wt L R i else 0) ≤
        (∑ i, if P (p.site u) i then wt L R i else 0) +
        (∑ i, if D i then wt L R i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : both L R p i
      · by_cases hd : D i
        · simp [P,hi,hd]
        · have hh : P (p.site u) i := ⟨hd,p,hp,rfl,hi⟩
          simp [hi,hh,hd]
      · by_cases hd : D i <;> by_cases hh : P (p.site u) i <;> simp [hi,hd,hh,hw]
    have h₂ : 1/2 ≤ ∑ i, if P (p.site u) i then wt L R i else 0 := by
      linarith only [h₁,hp.2.2.2,he]
    refine h₂.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : P (p.site u) i <;> simp [hi]
  · rintro x _ y _ i ⟨hi,p,hp,rfl,hl⟩ ⟨_,q,hq,rfl,hr⟩
    linarith only [hc i hi p q hp hq hl hr]

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
