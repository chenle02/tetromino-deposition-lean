/-
Le Chen. Joint independence on the original clock and walk space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedReads

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

variable {Ω : Type*} {data : LocalData Ω} {w : Ω × Profile ℝ} {r : ℕ}

lemma inside_eq (hn : good (data.N w.1)) (hr : 2 ≤ r) (a : Ω → Offers.Row) (n : ℕ) :
    inside data.v n r (record (central r) data w) =
      ((localFar data a n r w).2.1, cutG (localFar data a n r w)) := by
  let m : ℤ := (r / 2 : ℕ)
  apply Prod.ext
  · exact record_sum data w (-m) m (by dsimp [m]; omega) (Set.Subset.refl (central r))
  · exact congrArg₂ (· - ·)
      (readGain_eq hn (2 * (n : Time)) (middle_box hr))
      (readGain_eq hn n (middle_box hr))

lemma outside_eq (hn : good (data.N w.1)) (hr : 2 ≤ r) (a : Ω → Offers.Row) (n : ℕ) :
    outside data.v n r (record (central r)ᶜ data w) =
      (outer (localFar data a n r w), cutJ (localFar data a n r w)) := by
  let m : ℤ := (r / 2 : ℕ)
  have hm : m ≤ (r : ℤ) := by dsimp [m]; omega
  have hl : Set.Ico (-(r : ℤ)) (-m) ⊆ (central r)ᶜ := by
    intro i hi h
    exact (not_lt_of_ge (Set.mem_Ico.mp h).1) (Set.mem_Ico.mp hi).2
  have hu : Set.Ico m (r : ℤ) ⊆ (central r)ᶜ := by
    intro i hi h
    exact (not_lt_of_ge (Set.mem_Ico.mp hi).1) (Set.mem_Ico.mp h).2
  apply Prod.ext
  · let z := record (central r)ᶜ data w
    change spanSum z.2 (-(r : ℤ)) (-m) + spanSum z.2 m r =
      w.2 r - w.2 (-(r : ℤ)) - (w.2 m - w.2 (-m))
    dsimp only [z]
    rw [record_sum data w _ _ (neg_le_neg hm) hl, record_sum data w _ _ hm hu]
    ring
  · exact congrArg₂ (· - ·)
      (readGain_eq hn n (right_box hr)) (readGain_eq hn n (left_box hr))

lemma split_pairs [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {D : ℝ≥0}
    (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D)
    (hr : 2 ≤ r) (a : Ω → Offers.Row) (n : ℕ) :
    let f := localFar data a n r
    IndepFun (fun w => ((f w).2.1, cutG (f w))) (fun w => (outer (f w), cutJ (f w)))
      (P.prod ν) := by
  have hi := (record_split hc hw (central r)).comp
    (inside_meas data.v n r) (outside_meas data.v n r)
  exact hi.congr ((good_pair hc ν).mono fun _ h => inside_eq h hr a n)
    ((good_pair hc ν).mono fun _ h => outside_eq h hr a n)

end TetrominoDeposition.Endgame.Triple.Separation
