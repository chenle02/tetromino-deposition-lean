/-
Le Chen. T:line-variance, statement only. The first inequality of E:jar-price in
L:jar-price, Chapter 13.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.SpacingTarget
public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.EveryJar.HingeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing
open Cell.Competition (sliceEnd)

/-- The common ancestor uses the same ordinary leftmost parents at every price. -/
def meet (n : Counts) (b : Marks) (T : Time) (d : ℤ) : Prop :=
  jarAncestor n b true T 0 = jarAncestor n b true T d

/-- The qth box of C9 has ordinary sites −q through q and extra site q+1.
The last label, −1 in ZMod (2*q+2), is the extra clock. U and W are the
complete later and earlier words. V is the complementary middle word.
The selected ordinary component is split as A ++ D at the chosen gap. -/
structure Gap (q : ℕ) where
  slice : ℕ
  mask : ZMod (2*q+2) → Bool
  U : List (Ring.Letter (2*q+2))
  W : List (Ring.Letter (2*q+2))
  V : List (Ring.Letter (2*q+2))
  A : List (Ring.Letter (2*q+2))
  D : List (Ring.Letter (2*q+2))
  g : Mark
  wait : Bool

namespace Gap

variable {q : ℕ} (J : Gap q)

/-- In backward order a departure follows the gap and a wait precedes
it. Only a mark using E may witness a wait. -/
def valid (T : Time) (m : ℕ) : Prop :=
  J.slice < ⌈(T : ℝ)⌉₊ ∧ J.mask (-1) = true ∧
  (∀ z ∈ J.A ++ J.D, J.mask z.1 = true ∧ z.1 ≠ -1) ∧
  (∀ z ∈ J.V, J.mask z.1 = false) ∧ J.A.length + J.D.length ≤ m ∧
  if J.wait then J.g.2 = true ∧ ∃ a L, J.A = L ++ [(a,J.g)]
  else ∃ a L, J.D = (a,J.g) :: L

/-- Retain the outside information and test just the masked middle word.
No numerical spacing or interleaving with V is recorded. -/
def read (T : Time) (n : Counts) (b : Marks)
    (test : List (Ring.Letter (2*q+2)) → Prop) : Prop :=
  let s := sliceEnd T J.slice
  let t := sliceEnd T (J.slice+1)
  let R := windowWord (-q : ℤ) (2*q+2) n b
  (R t T = J.U ∧ R 0 s = J.W ∧ ((R s t).filter fun z => !(J.mask z.1)) = J.V) ∧
    test ((R s t).filter fun z => J.mask z.1)

/-- The ordinary record ignores every extra letter in the middle slice. -/
def ordinary (T : Time) (n : Counts) (b : Marks) : Prop :=
  J.read T n b fun X => (X.filter fun z => z.1 != -1) = J.A ++ J.D

/-- The insertion event fixes the sole extra mark for a departure.
For a wait only the second of the two extra marks is prescribed. -/
def success (T : Time) (n : Counts) (b : Marks) : Prop :=
  J.read T n b fun X =>
    if J.wait then ∃ e : Mark, X = J.A ++ (-1,e) :: (-1,J.g) :: J.D
    else X = J.A ++ (-1,J.g) :: J.D

end Gap

/-- Deterministic input from C10–C11. The family is fixed before the
clock realization. Its ordinary records are disjoint, and eventually
cover each good tie with a common ancestor. Success gives one unit on
the unclipped word. There is no probability estimate in this input. -/
def SelectedGaps : Prop :=
  ∀ T : Time, 2 ≤ T → ∀ d : ℤ, 1 ≤ d → (d : ℝ) ≤ T → ∀ (p : ℤ) (m : ℕ),
    ∃ S : (q : ℕ) → Set (Gap q),
      (∀ q, ∀ J ∈ S q, J.valid T m) ∧
      ∀ n : Counts, good n → ∀ b : Marks,
        (∀ q, ∀ J ∈ S q, ∀ K ∈ S q, J.ordinary T n b → K.ordinary T n b → J = K) ∧
        (jarSlope n b T d = p → meet n b T d → goodLists n T m →
          ∀ᶠ q : ℕ in atTop, ∃ J ∈ S q, J.ordinary T n b) ∧
        ∀ q, ∀ J ∈ S q, J.success T n b →
          let w := jarBoxLaunches n b T q
          jarTop d p (jarOrdinary w) + 1 ≤ jarTop (d+1) p (jarLineWord (jarStart d p, 0) w)

/-- First inequality of E:jar-price at M = 2. A single cap, hence a
single ordinary clock event, works simultaneously at all prices and
admissible separations. The constants precede the jar law and time. -/
def JarPrice.{u} : Prop :=
  ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧ ∀ T : Time, 2 ≤ T →
    ∃ m : ℕ, (m : ℝ) ≤ D * Real.log (2 + (T : ℝ)) ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        let G := {ω | goodLists (N ω) T m}
        let rate := c * leastMass μ / Real.log (2 + (T : ℝ)) ^ logPower μ
        NullMeasurableSet G P ∧ P.real Gᶜ ≤ C / (T : ℝ) ^ 2 ∧
        ∀ d : ℤ, 1 ≤ d → (d : ℝ) ≤ T → ∀ p : ℤ,
          rate * P.real {ω | jarSlope (N ω) (B ω) T d = p ∧ meet (N ω) (B ω) T d ∧ ω ∈ G} ≤
            jarHinge P N B T (d+1) p - jarHinge P N B T d p

/-- C13. G0 supplies the jar parameters and almost sure goodness,
C9 the finite box limits, C10–C11 the selection, and C12 the masses. -/
def PriceFromGaps.{u} : Prop :=
  LineModel.{u} → JarHinge.{u} → SelectedGaps → JarSpacing.{u} → JarPrice.{u}

end TetrominoDeposition.LineVariance.AncestorGain
