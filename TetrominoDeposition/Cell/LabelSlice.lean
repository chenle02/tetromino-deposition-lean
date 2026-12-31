/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowSpacingTarget
public import TetrominoDeposition.Cell.WordLawClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

variable {E : Type*}

/-- Read n arrivals after dropping the first j. -/
def chunk (X : ℕ → E) (j n : ℕ) : List E :=
  ((List.range n).map fun i => X (j+i)).reverse

lemma chunk_length (X : ℕ → E) (j n : ℕ) : (chunk X j n).length = n := by
  simp [chunk]

lemma chunk_join (X : ℕ → E) (j a b : ℕ) :
    chunk X j (a+b) = chunk X (j+a) b ++ chunk X j a := by
  simp only [chunk,List.range_add,List.map_append,List.map_map,comp_def,
    Nat.add_assoc,List.reverse_append]

lemma chunk_split (X : ℕ → E) (K : Time → ℕ) (hK : Monotone K) (hz : K 0 = 0)
    (hst : s ≤ t) (htT : t ≤ T) :
    chunk X 0 (K T) =
      chunk X (K t) (K T-K t) ++ chunk X (K s) (K t-K s) ++ chunk X (K 0) (K s-K 0) := by
  have e₁ := chunk_join X 0 (K s) (K t-K s)
  have e₂ := chunk_join X 0 (K t) (K T-K t)
  rw [Nat.add_sub_of_le (hK hst),zero_add] at e₁
  rw [Nat.add_sub_of_le (hK htT),zero_add] at e₂
  rw [hz,Nat.sub_zero,e₂,e₁,List.append_assoc]

lemma split_at_zero (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] (t : Time) :
    windowWord d L n B 0 t = segment d L n B t := by
  have e : Ring.total (Ring.sites L (shift d n)) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => (hn (i.val+d)).1
  simp only [windowWord,segment,e,Nat.sub_zero,zero_add]

lemma split_segment (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) :
    let R := windowWord d L n B
    segment d L n B T = R t T ++ R s t ++ R 0 s := by
  let C := Ring.sites L (shift d n)
  let X := labelStream (Ring.anchor C) (fun z => B (z.1+d,z.2))
  have hz : Ring.total C 0 = 0 := Finset.sum_eq_zero fun i _ => (hn (i.val+d)).1
  have e := chunk_split X (Ring.total C) (Ring.total_mono L (regular_shift hn d)) hz hst htT
  simp only [chunk,zero_add] at e
  exact e

end Competition

end TetrominoDeposition.Cell
