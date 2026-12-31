/-
Le Chen. The absolute cutoff contains the whole local start interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstPassage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {b : ℕ → ℝ} {d : ℝ} {n : ℕ} {j i : ℤ}

lemma in_cut (hj : j ∈ Gaussian.radius (Offers.window b d n))
    (hi : distance i j ≤ (n : ℝ) ^ d * b n ^ 2) :
    i ∈ Gaussian.radius (Offers.cut b d n) := by
  have hj' := (Incoming.in_radius.mp hj).trans (Nat.floor_le (by positivity))
  simp only [distance, Int.cast_zero, sub_zero] at hj'
  have h : i.natAbs ≤ Offers.cut b d n := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs, mul_assoc]
    calc
      |(i : ℝ)| ≤ |(i : ℝ) - j| + |(j : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le ((i : ℝ) - j) j
      _ ≤ _ := (add_le_add hi hj').trans_eq (two_mul _).symm
  rw [Gaussian.radius, Finset.mem_Icc]
  omega

lemma stay (hj : j ∈ Gaussian.radius (Offers.window b d n)) :
    j ∈ Gaussian.radius (Offers.cut b d n) :=
  in_cut hj (by simp only [distance, sub_self, abs_zero]; positivity)

lemma bounds {N : Counts} {A : Cell.Bits} {v : ℝ} {a : Offers.Row}
    (ha : Reads N (Cell.marks A) v n j a) (h : good N)
    (hj : j ∈ Gaussian.radius (Offers.window b d n)) (X : Profile ℝ) :
    limited .start j ((n : ℝ) ^ d * b n ^ 2) N A n X ≤
      Offers.best (Offers.cut b d n) a X + n * v ∧
    Offers.best (Offers.cut b d n) a X + n * v ≤ height N A n j X := by
  have hm := best_max ha h (stay hj) X
  constructor
  · obtain ⟨⟨cs, i, q⟩, ⟨hp, hi⟩, he⟩ :=
      (limited_max (b := A) h (show 0 ≤ (n : ℝ) ^ d * b n ^ 2 by positivity) .start n j X).1
    exact hm.2 ⟨(cs, i, q), ⟨hp, in_cut hj hi⟩, he⟩
  · obtain ⟨p, ⟨hp, _⟩, he⟩ := hm.1
    exact (full_max h A n j X).2 ⟨p, hp, he⟩

end TetrominoDeposition.Endgame.Triple.FirstInterval
