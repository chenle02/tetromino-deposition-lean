/-
Le Chen. Confined gains and the two pairs of observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedIntervals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

variable {Ω : Type*}

def confined (data : LocalData Ω) (s : Time) (y : ℤ) (k : ℕ) (w : Ω × Profile ℝ) :=
  data.gain s y w - data.loss .path s y k w

def readGain (v : ℝ) (s : Time) (y : ℤ) (k : ℕ) (z : WindowRecord) : ℝ :=
  pathReader s y k z - (s : ℝ) * v

lemma readGain_meas (v : ℝ) (s : Time) (y : ℤ) (k : ℕ) :
    Measurable (readGain v s y k) :=
  (pathReader_meas s y k).sub measurable_const

lemma readGain_eq {data : LocalData Ω} {w : Ω × Profile ℝ} (hn : good (data.N w.1))
    {S : Set ℤ} (s : Time) {y : ℤ} {k : ℕ}
    (h : ∀ i, distance i y ≤ (k : ℝ) → i ∈ S) :
    readGain data.v s y k (record S data w) = confined data s y k w := by
  have e := pathReader_eq (s := s) (y := y) (b := data.A w.1) (X := w.2)
    hn (Nat.cast_nonneg k) (record S data w)
    (fun i hi => ⟨(record_at data w (h i hi)).1, (record_at data w (h i hi)).2.1⟩)
    (fun i hi _ => (record_at data w (h i hi)).2.2)
  unfold readGain confined LocalData.gain LocalData.loss
  rw [e]
  ring

def inside (v : ℝ) (n r : ℕ) (z : WindowRecord) : ℝ × ℝ :=
  let m : ℤ := (r / 2 : ℕ)
  (spanSum z.2 (-m) m,
   readGain v (2 * (n : Time)) 0 (r / 8) z - readGain v n 0 (r / 8) z)

def outside (v : ℝ) (n r : ℕ) (z : WindowRecord) : ℝ × ℝ :=
  let m : ℤ := (r / 2 : ℕ)
  (spanSum z.2 (-(r : ℤ)) (-m) + spanSum z.2 m r,
   readGain v n r (r / 8) z - readGain v n (-(r : ℤ)) (r / 8) z)

lemma span_meas (i j : ℤ) : Measurable (fun z : WindowRecord => spanSum z.2 i j) :=
  Finset.measurable_sum _ fun _ _ => measurable_snd.eval

lemma inside_meas (v : ℝ) (n r : ℕ) : Measurable (inside v n r) :=
  (span_meas (-((r / 2 : ℕ) : ℤ)) (r / 2 : ℕ)).prodMk
    ((readGain_meas v (2 * (n : Time)) 0 (r / 8)).sub (readGain_meas v n 0 (r / 8)))

lemma outside_meas (v : ℝ) (n r : ℕ) : Measurable (outside v n r) :=
  ((span_meas (-(r : ℤ)) (-((r / 2 : ℕ) : ℤ))).add (span_meas (r / 2 : ℕ) r)).prodMk
    ((readGain_meas v n r (r / 8)).sub (readGain_meas v n (-(r : ℤ)) (r / 8)))

end TetrominoDeposition.Endgame.Triple.Separation
