/-
Le Chen. T:line-variance (c), statement only: the gain of the enlarged searches is never
negative, and its mean is the increment of the hinge expectation, E:jar-hinge. Finite words
first, then boxes that grow to the line. Book, Chapter 13 (E:jar-max, L:jar-gap, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.RaceTarget
public import TetrominoDeposition.EveryJar.ClockTarget
public import TetrominoDeposition.LineVariance.LineModelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.EveryJar

open Graphical LineVariance

/-- The heights after a finite word of launches, latest first, from the flat start. -/
def jarWordHeight : List JarLetter → Profile ℕ
  | [] => 0
  | z :: w => fun y =>
    let h := jarWordHeight w
    if y - z.1 ∈ footprint z.2 then raise z.2 (y - z.1) (shift z.1 h) else h y

/-- E:jar-max on a word: max(H(0), H(d) + p). -/
def jarTop (d p : ℤ) (w : List JarLetter) : ℤ :=
  max (jarWordHeight w 0 : ℤ) (jarWordHeight w d + p)

/-- The gain in the box of sites a, ..., a + L - 1: the largest final score of the enlarged
searches on the reassigned word, less that of the ordinary searches on the ordinary letters. -/
def jarGain (d p a : ℤ) (L : ℕ) (w : List JarLaunch) : ℤ :=
  jarTop (d + 1) p (jarBoxWord a L (jarStart d p, 0) w) - jarTop d p (jarOrdinary w)

/-- **The gain on finite words.** The largest final score of the two searches is the maximum of
the two heights, for every separation. The gain is nonnegative for the word of the line and for
the clipped word of every box. -/
def JarWordGain : Prop :=
  (∀ (d p : ℤ) (w : List JarLetter),
    IsGreatest (range (jarSearch (jarStart d p) w)) (jarTop d p w : WithBot ℤ)) ∧
  ∀ d : ℤ, 1 ≤ d → ∀ (p : ℤ) (w : List JarLaunch),
    jarTop d p (jarOrdinary w) ≤ jarTop (d + 1) p (jarLineWord (jarStart d p, 0) w) ∧
      ∀ (a : ℤ) (L : ℕ) [NeZero L], 0 ≤ jarGain d p a L w

/-- X_d = H_t(0) - H_t(d) on the line. -/
def jarSlope (n : Counts) (b : Marks) (t : Time) (d : ℤ) : ℤ :=
  (lineHeight n b t 0 : ℤ) - lineHeight n b t d

/-- U_d(p) = E (X_d - p)_+. -/
def jarHinge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (t : Time) (d p : ℤ) : ℝ :=
  ∫ ω, ((max (jarSlope (N ω) (B ω) t d - p) 0 : ℤ) : ℝ) ∂P

/-- The launches of the qth box. The ordinary sites are -q, ..., q, and q + 1 is the site of the
extra clock. -/
def jarBoxLaunches (n : Counts) (b : Marks) (t : Time) (q : ℕ) : List JarLaunch :=
  (jarSegment (-q : ℤ) (2 * q + 2) n b t).map (jarDecode (-q : ℤ))

/-- The gain in the qth box. -/
def jarBoxGain (n : Counts) (b : Marks) (t : Time) (d p : ℤ) (q : ℕ) : ℤ :=
  jarGain d p (-q : ℤ) (2 * q + 2) (jarBoxLaunches n b t q)

/-- **E:jar-hinge.** For every jar law, time, separation and integer price: the slope has mean zero
and the hinge expectation is finite. Almost surely, in every large box the ordinary searches are
those of the line and no extra launch is clipped. The box gains are nonnegative and integrable, and
their means converge to the increment of the hinge expectation, which is nonnegative. -/
def JarHinge.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ (t : Time) (d : ℤ), 1 ≤ d →
    let X := fun ω => (jarSlope (N ω) (B ω) t d : ℝ)
    Integrable X P ∧ (∫ ω, X ω ∂P) = 0 ∧
    ∀ p : ℤ,
      let U := fun e : ℤ => jarHinge P N B t e p
      let D := fun q ω => (jarBoxGain (N ω) (B ω) t d p q : ℝ)
      Integrable (fun ω => ((max (jarSlope (N ω) (B ω) t d - p) 0 : ℤ) : ℝ)) P ∧
      (∀ᵐ ω ∂P, ∀ᶠ q : ℕ in atTop,
        let w := jarBoxLaunches (N ω) (B ω) t q
        jarTop d p (jarOrdinary w) =
          max (lineHeight (N ω) (B ω) t 0 : ℤ) (lineHeight (N ω) (B ω) t d + p) ∧
        JarInside (-q : ℤ) (2 * q + 2) (jarStart d p, 0) w) ∧
      (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
      Tendsto (fun q => ∫ ω, D q ω ∂P) atTop (nhds (U (d + 1) - U d)) ∧
      U d ≤ U (d + 1)

/-- C9 of T:line-variance (c): L:jar-gap, Step 3. -/
def JarHingeGain.{u} : Prop := JarWordGain ∧ JarHinge.{u}

end TetrominoDeposition.EveryJar
