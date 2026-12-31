/-
Le Chen. Moving both endpoints preserves every prefix of a path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedReads
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

variable {n : Counts} {b : Marks} {s : Time} {y x q : ℤ} {w : Set Time} {cs : List ℤ}

lemma move_route (h : Route n b s y w cs x q) (d : ℤ) :
    Route (shift d n) (shiftMarks d b) s (y-d) w cs (x-d) q := by
  induction h with
  | stop hn => exact .stop fun v hv hc => hn v hv ((cover_shift d).mp hc)
  | @step y w u a g c rest x q hu hf hh hl hr _ ih =>
    have e : y-d-(a-d) = y-a := by omega
    rw [← e]
    refine .step (a := a-d) hu ?_ (by rwa [e]) (fun v hv hc =>
      hl v hv ((cover_shift d).mp hc)) hr ?_
    · change fires n b (a-d+d) u g
      rwa [sub_add_cancel]
    · rwa [show a-d+c = a+c-d by omega]

lemma back_route {d : ℤ} (h : Route (shift d n) (shiftMarks d b) s 0 w cs x q) :
    Route n b s d w cs (x+d) q := by
  have en : shift (-d) (shift d n) = n := by
    funext i
    simp [shift]
  have eb : shiftMarks (-d) (shiftMarks d b) = b := by
    funext p
    simp [shiftMarks]
  simpa only [en, eb, sub_neg_eq_add, zero_add] using move_route h (-d)

/-- Equality of the two sets of offers, before taking either supremum.
The input profile need not be pinned. -/
lemma move_limited (n : Counts) (b : Cell.Bits) (X : Profile ℝ) (t : Time) (k : ℝ) (d : ℤ) :
    limited .path 0 k (shift d n) (b ∘ Cell.bitShift d) t (shift d X) =
      limited .path d k n b t X := by
  unfold limited
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨⟨cs,x,q⟩, ⟨hp,hw⟩,hv⟩
    refine ⟨(cs,x+d,q), ⟨?_,?_⟩, hv⟩
    · exact back_route (n := n) (b := Cell.marks b) (d := d) hp
    · simpa [Within, distance] using hw
  · rintro ⟨⟨cs,x,q⟩, ⟨hp,hw⟩,hv⟩
    refine ⟨(cs,x-d,q), ⟨?_,?_⟩, ?_⟩
    · have h : Route n (Cell.marks b) 0 d (Set.Ioc 0 t) cs x q := hp
      have h' := move_route h d
      rw [sub_self] at h'
      exact h'
    · simpa [Within, distance] using hw
    · simpa [offer, shift] using hv

end TetrominoDeposition.Endgame.Triple.Separation
