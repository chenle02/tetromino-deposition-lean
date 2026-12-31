/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.ReachTarget
public import TetrominoDeposition.Cell.DeficitClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {ι Ω : Type*} [LinearOrder ι]
  {A B : ι → Set Ω} {a : ι} {s : Finset ι}

/-- At ordered cuts a prefix condition increases, and a suffix
condition decreases. Only the most recent earlier cut matters in
the intersection of a new event with all previous trials together. -/
def cutTrials (A B : ι → Set Ω) (s : Finset ι) :=
  ⋃ i ∈ s, A i ∩ B i

lemma trials_insert (A B : ι → Set Ω) (a : ι) (s : Finset ι) :
    cutTrials A B (insert a s) = A a ∩ B a ∪ cutTrials A B s := by
  simp [cutTrials]

def cutOrder [MeasurableSpace Ω] (P : Measure Ω) (A B : ι → Set Ω) :=
  ∀ᵐ x ∂P, (Monotone fun i => x ∈ A i) ∧ (Antitone fun i => x ∈ B i)

lemma trials_last [MeasurableSpace Ω] {P : Measure Ω} (h : cutOrder P A B)
    (hs : s.Nonempty) (hx : ∀ i ∈ s, i < a) :
    P.real (cutTrials A B s ∩ (A a ∩ B a)) = P.real (A (s.max' hs) ∩ B a) := by
  have hm := s.max'_mem hs
  have hj := (hx _ hm).le
  apply measureReal_congr
  filter_upwards [h] with x hx
  obtain ⟨ha,hb⟩ := hx
  simp only [cutTrials,mem_inter_iff,mem_iUnion]
  constructor
  · rintro ⟨⟨i,hi,h,_⟩,_,h'⟩
    exact ⟨ha (s.le_max' _ hi) h,h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨_,hm,h,hb hj h'⟩,ha hj h,h'⟩

end TetrominoDeposition.Cell
