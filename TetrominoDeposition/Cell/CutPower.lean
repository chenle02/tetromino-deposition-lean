/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PassageTest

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
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma cut_below {S : ℝ} (ht : 1 ≤ T) (hs : tp T 890 ≤ S) (hu : S ≤ 3*T)
    (hm : 3*tp T 800 ≤ tp T 801) :
    tp T 712 ≤ S^((4:ℝ)/5) ∧ S^((4:ℝ)/5) ≤ tp T 801 := by
  have hp := (tp_pos ht 890).trans_le hs
  have h₁ : 0 ≤ T := zero_le_one.trans ht
  constructor
  · refine le_trans ?_ (Real.rpow_le_rpow (tp_pos ht 890).le hs (by norm_num : (0:ℝ) ≤ 4/5))
    unfold tp
    rw [← Real.rpow_mul h₁]
    exact le_of_eq (by norm_num)
  refine (Real.rpow_le_rpow hp.le hu (by norm_num : (0:ℝ) ≤ 4/5)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) h₁]
  have h₂ : (3:ℝ)^((4:ℝ)/5) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (4:ℝ)/5 ≤ 1)
  refine (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg h₁ _)).trans ?_
  simpa only [tp,show (800:ℝ)/1000 = 4/5 by norm_num] using hm

lemma track_cut (ht : 1 ≤ T) (hs : tp T 890 ≤ (s:ℝ)) (hu : (s:ℝ) ≤ 3*T)
    (hm : 3*tp T 800 ≤ tp T 801) :
    ∃ j : ℕ, tp T 712/2 ≤ (trackTime s j:ℝ) ∧ (trackTime s j:ℝ) ≤ tp T 801 := by
  let Y := (s:ℝ)^((4:ℝ)/5)
  have hp : 0 < (s:ℝ) := (tp_pos ht 890).trans_le hs
  obtain ⟨hy,hy'⟩ := cut_below ht hs hu hm
  have hx : ∃ j, (trackTime s j:ℝ) ≤ Y := by
    obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one
      (div_pos ((tp_pos ht 712).trans_le hy) hp) (sub_lt_self _ share_pos : 1-share < 1)
    exact ⟨i,by rw [track_real]; exact ((lt_div_iff₀ hp).mp hi).le⟩
  let j := Nat.find hx
  refine ⟨j,?_,(Nat.find_spec hx).trans hy'⟩
  cases hj : j with
  | zero =>
    rw [track_initial]
    linarith only [hp,hs,tp_mono ht (by norm_num : (712:ℝ) ≤ 890)]
  | succ i =>
    have hi : Y < (trackTime s i:ℝ) :=
      lt_of_not_ge (Nat.find_min hx (show i < j by omega))
    rw [track_succ,remaining_real,share]
    change tp T 712 ≤ Y at hy
    linarith only [hi,hy,tp_pos ht 712]

end Chord

end TetrominoDeposition.Cell
