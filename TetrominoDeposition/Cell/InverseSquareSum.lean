/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.DyadicTotal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma strip_square_step (h : 1 ≤ p) (hb : 0 ≤ B) (hc : C*p^2 ≤ B) :
    C ≤ 2*B/p-2*B/(p+1) := by
  have hp := zero_lt_one.trans_le h
  refine ((le_div_iff₀ (by positivity : 0 < p^2)).mpr hc).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hb]

lemma square_total (G : ℕ → ℝ) (hb : 0 ≤ B)
    (hg : ∀ i, G i*((i:ℝ)+1)^2 ≤ B) (k : ℕ) :
    ∑ i ∈ Finset.range k, G i ≤ 2*B := by
  suffices (∑ i ∈ Finset.range k, G i) ≤ 2*B-2*B/(k+1:ℝ) by
    exact this.trans (sub_le_self _ (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := strip_square_step (by simp : (1:ℝ) ≤ k+1) hb (hg k)
    linarith only [h,ih]

lemma square_union (G : ℕ → Set Ω) (hb : 0 ≤ B)
    (hg : ∀ i, P.real (G i)*((i:ℝ)+1)^2 ≤ B) :
    P.real (⋃ i, G i) ≤ 2*B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*B),ofReal_measureReal]
  refine (measure_iUnion_le _).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun k => ?_
  have hu := ENNReal.ofReal_le_ofReal (square_total (fun i => P.real (G i)) hb hg k)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hu
  simpa only [ofReal_measureReal (measure_ne_top P _)] using hu

end Chord

end TetrominoDeposition.Cell
