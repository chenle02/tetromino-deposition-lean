/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SplitPiece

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
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

lemma range_parts (hu : s ≤ u) (ht : u ≤ t) (hi : i ∈ weightsAt n m s u x z)
    (hj : j ∈ weightsAt n m u t z y)
    (hm : inRange n m d ν Z s t x y (i+j)) :
    inRange n m d ν Z s u x z i ∧ inRange n m d ν Z u t z y j := by
  constructor
  · rintro p ⟨l,hl,Y,r,hr,q,hq,he,hp⟩
    exact hm p ⟨l,⟨hl.1,hl.2.trans ht⟩,Y,r,hr,q+j,weight_add hl.2 ht hq hj,by omega,hp⟩
  rintro p ⟨l,hl,Y,r,hr,q,hq,he,hp⟩
  exact hm p ⟨l,⟨hu.trans hl.1,hl.2⟩,Y,i+r,weight_add hu hl.1 hi hr,q,hq,by omega,hp⟩

lemma divide_in_range (hu : s ≤ u) (ht : u ≤ t) (hk : k ∈ weightsAt n m s t x y)
    (hm : inRange n m d ν Z s t x y k) :
    ∃ z i j, k = i+j ∧ i ∈ weightsAt n m s u x z ∧ j ∈ weightsAt n m u t z y ∧
      inRange n m d ν Z s u x z i ∧ inRange n m d ν Z u t z y j := by
  obtain ⟨cs,hcs⟩ := hk
  obtain ⟨z,l,r,i,j,hj,hi,_,rfl⟩ := cut_route hu ht hcs
  exact ⟨z,i,j,rfl,⟨r,hi⟩,⟨l,hj⟩,range_parts hu ht ⟨r,hi⟩ ⟨l,hj⟩ hm⟩

lemma extended_pay (hn : good n) (hd : exactDepth n) (hs : t ≤ s)
    (hl : s ≤ l) (hu : l ≤ t+u) (hk : k ∈ weightsAt n m s l x y) (b : ℝ) :
    piecePay b x y k ≤ lineScore n m y (spanWindow t u) .output b := by
  have h : leg n m s l x y b (piecePay b x y k) := ⟨k,best_weight hn hl hk,rfl⟩
  have h₁ := leg.join hn hs hl (leg.stay hn hs) h
  have h₂ := leg.join hn (hs.trans hl) hu h₁ (leg.stay hn hu)
  rw [zero_add,add_zero] at h₂
  exact leg.to_output (v:=spanWindow t u) h₂ hn hd

end Chord

end TetrominoDeposition.Cell
