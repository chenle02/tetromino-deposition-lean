/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridControl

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

def segmentPay (n : Counts) (m : Marks) (v : ℝ → ℝ) (d : Time)
    (ν Z w E : ℝ) (s t : Time) :=
  ∀ x y k : ℤ, k ∈ weightsAt n m s t x y → inRange n m d ν Z s t x y k →
    piecePay w x y k ≤ ((t:ℝ)-s)*v w+E

lemma segmentPay.raise (h : segmentPay n m v d ν Z w E s t) (he : E ≤ F) :
    segmentPay n m v d ν Z w F s t :=
  fun _ _ _ hk hz => (h _ _ _ hk hz).trans (add_le_add_right he _)

lemma segmentPay.merge (hu : s ≤ u) (ht : u ≤ t)
    (h₁ : segmentPay n m v d ν Z w e s u) (h₂ : segmentPay n m v d ν Z w E u t)
    (he : e+E ≤ F) : segmentPay n m v d ν Z w F s t := by
  intro x y k hk hz
  obtain ⟨z,i,j,rfl,hi,hj,h₃,h₄⟩ := divide_in_range hu ht hk hz
  rw [pay_add w x z]
  linarith only [h₁ _ _ _ hi h₃,h₂ _ _ _ hj h₄,he]

structure SlicePay (n : Counts) (m : Marks) (v : ℝ → ℝ) (d : Time)
    (ν Z w E : ℝ) (s t : Time) : Prop where
  whole : segmentPay n m v d ν Z w (112*E) s t
  front : ∀ u ∈ Icc s t, segmentPay n m v d ν Z w (2048*E) s u
  back : ∀ u ∈ Icc s t, segmentPay n m v d ν Z w (2048*E) u t
  inner : ∀ u l : Time, s ≤ u → u ≤ l → l ≤ t → segmentPay n m v d ν Z w (4096*E) u l

end Chord

end TetrominoDeposition.Cell
