/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SliceMerge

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

def spatialTest (n : Counts) (m : Marks) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  ∀ Z : ℝ, 0 ≤ Z → ∀ y : ℤ, |relativeSite d ν (t+s) y| ≤ Z →
    lineScore n m y (spanWindow t s) .output w ≤
      (s:ℝ)*v w + 112*(e*(1+Z/J))

lemma test_whole (hn : good n) (hd : exactDepth n) (hz : 0 ≤ Z)
    (ht : spatialTest n m v d ν J w e t s) :
    segmentPay n m v d ν Z w (112*(e*(1+Z/J))) t (t+s) := by
  intro x y k hk hm
  have h := ht Z hz y (hm _ (last_mem le_self_add hk d ν))
  rw [NNReal.coe_add,add_sub_cancel_left]
  exact (extended_pay hn hd le_rfl le_self_add le_rfl hk w).trans h

lemma relative_end (hd : |ν| ≤ 1) (hs : (s:ℝ) ≤ 2) (hu : l ∈ Icc t (t+s))
    (hp : |relativeSite d ν l y| ≤ Z) : |relativeSite d ν (t+s) y| ≤ Z+2 := by
  have h₁ : (t:ℝ) ≤ l := hu.1
  have h₂ : (l:ℝ) ≤ t+s := by simpa using (show (l:ℝ) ≤ ((t+s:Time):ℝ) from hu.2)
  have h₃ : |ν*((t:ℝ)+s-l)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h₂) hd).trans (by linarith)
  rw [show relativeSite d ν (t+s) y = relativeSite d ν l y+ν*((t:ℝ)+s-l)
    by unfold relativeSite; rw [NNReal.coe_add]; ring]
  exact (abs_add_le _ _).trans (add_le_add hp h₃)

end Chord

end TetrominoDeposition.Cell
