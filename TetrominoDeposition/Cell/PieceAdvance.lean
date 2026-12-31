/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.SelectedTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma advance (hv : ConvexOn ℝ univ v) (hw : |w| < a)
    (he : 0 < e) (hE : 0 ≤ E) (hl : 0 < (l:ℝ)) (hs : l ≤ s)
    (hm : atBudget v a w e E s x l y)
    (hp : fourTests v a l ((x:ℝ)-y) (pieceTolerance s e l) w p ((z:ℝ)-y)) :
    atBudget v a w e E s x (remainingPart l) z ∧
    remainingValue v a e s x l y ≤ p + remainingValue v a e s x (remainingPart l) z := by
  obtain ⟨h₁,h₂⟩ := trackingBudget v hv a w s e E l ((x:ℝ)-y)
    hw he hE hl hs hm p _ hp
  rw [show (x:ℝ)-y-((z:ℝ)-y) = (x:ℝ)-z by ring] at h₁ h₂
  unfold atBudget remainingValue
  rw [remaining_real]
  exact ⟨h₁,by linarith only [h₂]⟩

def chooseEarlier (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (s l : Time)
    (a e : ℝ) (x y : ℤ) :=
  selectedSite N M (remainingPart l) (takenPart l) y
    (centreTest v a l ((x:ℝ)-y) (pieceTolerance s e l))

lemma advance_ae (hc : MarkedClocks α P N M) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E) (hl : 0 < (l:ℝ)) (hs : l ≤ s)
    (hm : atBudget v a w e E s x l y) :
    let J := chooseEarlier N M v s l a e x y
    let V := remainingValue v a e s x
    ∀ᵐ ω ∂P, ω ∉ failedPiece N M v l a ((x:ℝ)-y) (pieceTolerance s e l) w y →
      atBudget v a w e E s x (remainingPart l) (J ω) ∧
      ∃ k ∈ weightsAt (N ω) (marks (M ω)) (remainingPart l) l (J ω) y,
        V l y ≤ (k:ℝ)+V (remainingPart l) (J ω) := by
  intro J V
  filter_upwards [search_event hc.1] with ω hn hb
  obtain ⟨k,hk,hp⟩ := tested_pay hn.1 hn.2 (marks (M ω)) v l a ((x:ℝ)-y)
    (pieceTolerance s e l) w y (fun _ ht => piece_bracket _ _ _ _ _ _ _ hb ht)
  have h := advance hv hw he hE hl hs hm (p:=(k:ℝ)) (z:=J ω) hp
  exact ⟨h.1,k,hk,h.2⟩

end Chord

end TetrominoDeposition.Cell
