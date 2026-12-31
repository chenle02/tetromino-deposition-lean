/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.BoundedPiece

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

/-- Upper tests inside a piece, with one fixed upper bound on
relative position and one common error for all subintervals. -/
def partTest (n : Counts) (m : Marks) (v : ℝ → ℝ) (d : Time)
    (ν Z w E : ℝ) (s t : Time) :=
  ∀ u l : Time, s ≤ u → u ≤ l → l ≤ t → ∀ x y k : ℤ,
    k ∈ weightsAt n m u l x y → inRange n m d ν Z u l x y k →
      piecePay w x y k ≤ ((l:ℝ)-u)*v w+E

def pieceError (v : ℝ → ℝ) (b E : ℝ) (s : Time) (x y k : ℤ) :=
  (s:ℝ)*v b - piecePay b x y k + 2*E

lemma whole_piece (ht : ∀ w ∈ f, partTest n m v d ν Z w E t (t+s))
    (hb : b ∈ f) (hk : k ∈ weightsAt n m t (t+s) x y)
    (hz : inRange n m d ν Z t (t+s) x y k) :
    E ≤ pieceError v b E s x y k ∧
      ∀ w ∈ f, tiltGain v b w s ((x:ℝ)-y) ≤ pieceError v b E s x y k-E := by
  have hi (w) (hw : w ∈ f) := ht w hw _ _ le_rfl le_self_add le_rfl x y k hk hz
  simp only [NNReal.coe_add,add_sub_cancel_left] at hi
  constructor
  · unfold pieceError
    linarith only [hi b hb]
  intro w hw
  unfold pieceError tiltGain piecePay
  unfold piecePay at hi
  linarith only [hi w hw]

lemma tail_gain (ht : ∀ w ∈ f, partTest n m v d ν Z w E t (t+s))
    (hb : b ∈ f) (hu : u ∈ Icc t (t+s))
    (hi : i ∈ weightsAt n m t u x z) (hj : j ∈ weightsAt n m u (t+s) z y)
    (hz : inRange n m d ν Z t (t+s) x y (i+j)) (hw : w ∈ f) :
    tiltGain v b w (((t+s:Time):ℝ)-u) ((z:ℝ)-y) ≤ pieceError v b E s x y (i+j) := by
  obtain ⟨h₁,h₂⟩ := range_parts hu.1 hu.2 hi hj hz
  have h₃ := ht b hb _ _ le_rfl hu.1 hu.2 _ _ _ hi h₁
  have h₄ := ht w hw _ _ hu.1 hu.2 le_rfl _ _ _ hj h₂
  rw [pieceError,pay_add b x z]
  unfold piecePay at h₃ h₄ ⊢
  unfold tiltGain
  rw [NNReal.coe_add] at h₄ ⊢
  linarith only [h₃,h₄]

end Chord

end TetrominoDeposition.Cell
