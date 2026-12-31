/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RecordLabels
public import TetrominoDeposition.Cell.WindowSpacingClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

lemma pair_nonneg (α : unitInterval) (h : Time) (m : ℕ) : 0 ≤ pairFactor α h m :=
  div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) α.2.1) (by positivity)

lemma pair_antitone (α : unitInterval) (h : Time) : Antitone (pairFactor α h) := by
  intro a b hab
  have e : (a:ℝ) ≤ b := by exact_mod_cast hab
  apply div_le_div_of_nonneg_left _ (by positivity)
  · exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) α.2.1

lemma record_mass (g : MarkedClocks α P N B) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) (hl : J.inside.length ≤ m) :
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    pairFactor α (t-s) m * P.real {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)} ≤
      P.real {ω | J.success (R t T ω) (R s t ω) (R 0 s ω)} := by
  intro R
  let E := {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)}
  rcases E.eq_empty_or_nonempty with he|⟨ω,hω⟩
  · rw [show {ω | J.chosen (R t T ω) (R s t ω) (R 0 s ω)} = ∅ from he,
      measureReal_empty,mul_zero]
    exact measureReal_nonneg
  obtain ⟨A,D,V,ha⟩ := GapTag.chosen.labels (J:=J)
    (d:=d) (U:=windowWord d L (N ω) (B ω) t T) (W:=windowWord d L (N ω) (B ω) 0 s)
    (X:=windowWord d L (N ω) (B ω) s t) hω
  have eq := spacingMass d L s t T hst htT α Ω P N B g (mask d J.part) (lastLabel L)
    (mask_last _ _) (windowWord d L (N ω) (B ω) t T)
    (windowWord d L (N ω) (B ω) 0 s) A D V ha.good ha.far
  refine le_trans ?_ (eq.symm.le.trans (measureReal_mono ?_))
  · exact mul_le_mul (pair_antitone _ _ (ha.length.trans_le hl))
      (measureReal_mono fun _ h => ha.choose h) measureReal_nonneg (pair_nonneg _ _ _)
  · exact fun _ h => ha.insert h

end Competition

end TetrominoDeposition.Cell
