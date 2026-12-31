/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentReadTarget
public import TetrominoDeposition.Cell.MedianRampsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Time sets for the strip in moving coordinates on a child (a,b]. -/
def stripTimes (T a b : Time) (ν : ℝ) (W : ℕ) (i y : ℤ) : Set Time :=
  {t | t ∈ Ioc a b ∧ relativeSite T ν t y ∈ Ico ((i:ℝ)*W) (((i:ℝ)+1)*W)}

def clearSpan (F : ℤ → Set Time) (y : ℤ) (s t : Time) :=
  ∀ r ∈ Icc s t, r ∉ F y

/-- Backward offsets, including stays. After a launch the recursive
query excludes that launch, but the next vertical test includes its
time. Thus a jump tests both sites. -/
def avoids (F : ℤ → Set Time) (n : Counts) (b : Bits) :
    Bool → Time → ℤ → List ℤ → Prop
  | top,t,y,[] => clearSpan F y 0 t ∧ ∀ r ∈ queryTimes top 0 t, ¬ ring n y r
  | top,t,y,c::l => ∃ r ∈ queryTimes top 0 t, ring n y r ∧
      (∀ s ∈ queryTimes top 0 t, ring n y s → s ≤ r) ∧
      c ∈ readers (cell (b (y,leftLim (n y) r))) ∧ clearSpan F y r t ∧
      avoids F n b false r (y+c) l

def sameExterior (T : Time) (F : ℤ → Set Time) (x y : Counts × Bits) :=
  ∀ z : ℤ, ∀ t ∈ Ioc 0 T, t ∉ F z → ∀ g,
    fires x.1 (marks x.2) z t g ↔ fires y.1 (marks y.2) z t g

def wordPay (u : ℝ) (l : List ℤ) : ℝ :=
  (l.count 0 : ℝ) + u * (l.sum : ℝ)

/-- For an empty avoiding family the upper ramp has limit zero at
minus infinity and the lower ramp has limit minus infinity. Apply the
real floor d in either case. -/
def avoidRamp (u : ℝ) (side : Bool) (m z q d : ℝ) : Option (List ℤ) → ℝ
  | none => if side then max d 0 else d
  | some l => max d (rampTail side m z q (wordPay u l))

end Chord

open Chord

/-- The same maximizing word serves every strip in every child.
The avoiding family and its maximizing word are determined by the
marked launches outside the forbidden set. -/
def AvoidStrips : Prop :=
  (∀ T a b ν W i y, OrdConnected (stripTimes T a b ν W i y)) ∧
  ∀ (T : Time) (u : ℝ), ∃ pickPath : Counts × Bits → List ℤ,
    (∀ l, MeasurableSet {x | pickPath x = l}) ∧
    (∀ x, good x.1 → exactDepth x.1 →
      wordValue 0 (pickPath x) ∈ routes x.1 (marks x.2) 0 T 0 ∧
      wordPay u (pickPath x) = recordScore T u (x.1,marks x.2)) ∧
    ∀ F : ℤ → Set Time, (∀ y, OrdConnected (F y)) →
      ∃ (A : Counts × Bits → Set (List ℤ)) (best : Counts × Bits → Option (List ℤ)),
        (∀ l, MeasurableSet {x | l ∈ A x}) ∧
        MeasurableSet {x | pickPath x ∉ A x} ∧
        (∀ p, MeasurableSet {x | best x = p}) ∧
        (∀ x, good x.1 →
          (∀ l, l ∈ A x ↔ avoids F x.1 x.2 true T 0 l) ∧
          (∀ l ∈ A x, wordValue 0 l ∈ routes x.1 (marks x.2) 0 T 0) ∧
          (best x = none ↔ A x = ∅) ∧
          ∀ l, best x = some l → l ∈ A x ∧
            IsGreatest (wordPay u '' A x) (wordPay u l)) ∧
        (∀ x y, good x.1 → good y.1 → sameExterior T F x y →
          A x = A y ∧ best x = best y) ∧
        ∀ side m z q,
          let J := fun p : (Counts × Bits) × ℝ => avoidRamp u side m z q p.2 (best p.1)
          Measurable J ∧ ∀ x, good x.1 → exactDepth x.1 → ∀ d,
            let G := rampTail side m z q (recordScore T u (x.1,marks x.2))
            d ≤ J (x,d) ∧ J (x,d) ≤ max d G ∧
            (pickPath x ∈ A x → J (x,d) = max d G)

end TetrominoDeposition.Cell
