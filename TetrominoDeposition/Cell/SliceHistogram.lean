/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import TetrominoDeposition.Cell.WindowWordsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

def sliceWord (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Bits) (s t : Time) :=
  (windowWord d L n B s t).map (decode d)

def lettersFrom (j : ℤ) (H : List Letter) := H.filter fun z => z.1 == j

lemma no_ordinary (d j : ℤ) (X : List (Label L))
    (h : ¬∃ i : ZMod L, d+i.val = j) :
    lettersFrom j (keepOrdinary (X.map (decode d))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz he
  obtain ⟨q,hq,eq⟩ := List.mem_filterMap.mp hz
  obtain ⟨⟨i,e⟩,_,rfl⟩ := List.mem_map.mp hq
  by_cases g : i.val+1 < L
  · simp [decode,g] at eq
    subst z
    exact h ⟨i,by simpa using he⟩
  · simp [decode,g] at eq

lemma site_subcount (d : ℤ) (X : List (Label L)) (i : ZMod L) :
    (lettersFrom (d+i.val) (keepOrdinary (X.map (decode d)))).length ≤
      (X.filter fun z => z.1 == i).length := by
  induction X with
  | nil => exact le_rfl
  | cons z X ih =>
    rcases z with ⟨a,e⟩
    by_cases h : a.val+1 < L
    · by_cases eq : a = i
      · subst a
        simpa [lettersFrom,keepOrdinary,decode,h] using ih
      · have ne : a.val ≠ i.val := fun g => eq (ZMod.val_injective L g)
        simpa [lettersFrom,keepOrdinary,decode,h,eq,ne,-ZMod.natCast_val] using ih
    · by_cases eq : a = i
      · subst a
        simp [lettersFrom,keepOrdinary,decode,h] at ih ⊢
        omega
      · simpa [lettersFrom,keepOrdinary,decode,h,eq] using ih

lemma site_bound (hn : regular n) (B : Bits) (d : ℤ) (L : ℕ) [NeZero L] (hst : s ≤ t)
    (j : ℤ) :
    (lettersFrom j (keepOrdinary (sliceWord d L n B s t))).length ≤ n j t - n j s := by
  by_cases h : ∃ i : ZMod L, d+i.val = j
  · obtain ⟨i,rfl⟩ := h
    exact (site_subcount d _ i).trans_eq (by rw [window_histogram hn B d hst,add_comm d])
  · rw [sliceWord,no_ordinary _ _ _ h,List.length_nil]
    exact Nat.zero_le _

end Competition

end TetrominoDeposition.Cell
