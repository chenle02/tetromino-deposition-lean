/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementTarget
public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.NullCrossings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

namespace StripAgreement

/-- On a retained site the entire count path agrees. This also gives
the same index into the mark sequence at every launch. -/
lemma retained {S : Set ℤ} {z : ℤ} (hz : z ∈ S) (p : Film × Film) (r : Time) (e : Mark) :
    fired (spliceRows S p) z r e ↔ fired p.1 z r e := by
  have hc : frames (spliceRows S p) z = frames p.1 z := by
    change (tape (spliceRows S p)).1 z = (tape p.1).1 z
    simp only [spliceRows_tape, takeRows, ite_eq_left hz]
  unfold fired fires ring
  rw [hc, spliceRows_tape]
  simp only [takeRows, ite_eq_left hz]

/-- The local row is tested at elapsed time, the strip at absolute time. -/
lemma outside_row {T a l t : Time} {ν : ℝ} {W : ℕ} {i z : ℤ}
    (ht : t ∈ Ioc a (a+l)) (hout : t ∉ stripTimes T a (a+l) ν W i z) :
    z + ⌊-ν * ((T : ℝ) - a) + ν*((t-a : Time) : ℝ)⌋ ∈ (inStrip W i)ᶜ := by
  intro hin
  apply hout
  refine ⟨ht, ?_⟩
  have h := (integer_strip i z W (-ν * ((T : ℝ) - a)) ν (t-a)).mpr hin
  rwa [show relativeSite T ν t z =
    (z:ℝ) + -ν * ((T : ℝ) - a) + ν*((t-a : Time) : ℝ) by
      rw [relativeSite, NNReal.coe_sub ht.1.le]
      ring]

end StripAgreement

end TetrominoDeposition.Cell
