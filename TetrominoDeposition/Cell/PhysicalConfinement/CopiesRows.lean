/-
Le Chen. The two moving strips use disjoint translated rows. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface
public import TetrominoDeposition.Cell.StripAgreementRows
public import TetrominoDeposition.Cell.StripAgreementUnwind

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

def keepRows (b ζ : ℝ) : Set ℤ := {j | (j : ℝ) ≤ 4 * ζ * b ^ 2}

private lemma translated_row {t : Time} (ht : 0 < (t : ℝ)) (z b : ℝ) (r : Time) (i : ℤ) :
    (i : ℝ) - z - modBackAge 0 t r * b ^ 2 / (t : ℝ) =
      i + (-z - b ^ 2 + b ^ 2 / (t : ℝ) * r) := by
  rw [modBackAge,zero_add]
  field_simp
  ring

private lemma other_row {S : Set ℤ} {j : ℤ} (hj : j ∉ S) (p : Film × Film)
    (r : Time) (e : Mark) :
    fired (spliceRows S p) j r e ↔ fired p.2 j r e := by
  have hc : frames (spliceRows S p) j = frames p.2 j := by
    change (tape (spliceRows S p)).1 j = (tape p.2).1 j
    simp only [spliceRows_tape, takeRows, ite_eq_right hj]
  unfold fired fires ring
  rw [hc, spliceRows_tape]
  simp only [takeRows, ite_eq_right hj]

def readBits (g : Film) : Counts × Bits := (frames g, flags g)

lemma readBits_meas : Measurable readBits := frames_meas.prodMk flags_meas

private lemma readBits_fire (g : Film) (i : ℤ) (r : Time) (e : Mark) :
    fires (readBits g).1 (marks (readBits g).2) i r e ↔ fired g i r e := by
  rw [fired,tape_eq]
  rfl

open StripAgreement in
lemma separated_rows {t : Time} {v : SlideList} {z b ζ : ℝ} {k : ℤ}
    (ht : 0 < (t : ℝ)) (hw : 1 < ζ * b ^ 2) (hk : 9 * ζ * b ^ 2 ≤ (k : ℝ))
    (p : Film × Film)
    (h₀ : aligned t v (-z - b ^ 2) (b ^ 2 / (t : ℝ)) (spliceRows (keepRows b ζ) p))
    (h₁ : aligned t v (-z - b ^ 2) (b ^ 2 / (t : ℝ)) p.1)
    (h₂ : aligned t v (-z - b ^ 2) (b ^ 2 / (t : ℝ)) p.2) :
    let U := readBits ∘ windFilm (undoSlides v)
    let X := U (spliceRows (keepRows b ζ) p)
    sameExterior t (excluded t z b ζ) X (U p.1) ∧
    sameExterior t (excluded t (z + k) b ζ) X (U p.2) := by
  dsimp only [comp_apply]
  constructor
  · intro i r hr ho e
    rw [readBits_fire, readBits_fire, h₀ r hr, h₁ r hr]
    apply StripAgreement.retained
    have hi := (abs_le.mp (not_lt.mp (show ¬ 4 * ζ * b ^ 2 <
      |(i : ℝ) - z - modBackAge 0 t r * b ^ 2 / (t : ℝ)| from ho))).2
    rw [translated_row ht] at hi
    change (↑(i + ⌊-z - b ^ 2 + b ^ 2 / (t : ℝ) * r⌋) : ℝ) ≤ 4 * ζ * b ^ 2
    rw [Int.cast_add]
    exact le_trans (add_le_add_right (Int.floor_le _) _) hi
  intro i r hr ho e
  rw [readBits_fire, readBits_fire, h₀ r hr, h₂ r hr]
  apply other_row
  have hi := (abs_le.mp (not_lt.mp (show ¬ 4 * ζ * b ^ 2 <
    |(i : ℝ) - (z + k) - modBackAge 0 t r * b ^ 2 / (t : ℝ)| from ho))).1
  rw [translated_row ht] at hi
  change ¬ (↑(i + ⌊-z - b ^ 2 + b ^ 2 / (t : ℝ) * r⌋) : ℝ) ≤ 4 * ζ * b ^ 2
  rw [Int.cast_add]
  linarith only [hi, hw, hk, Int.lt_floor_add_one (-z - b ^ 2 + b ^ 2 / (t : ℝ) * r)]

end TetrominoDeposition.Cell.PhysicalConfinement
