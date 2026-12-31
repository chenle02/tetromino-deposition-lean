/-
Le Chen. IV.2 for R1 and R2. Statement only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RefillTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (Scales radius)

universe u

namespace AnchorShell

/-- Displacement from the appropriate side of the cut, including both
faces at an observation time. The price is compared to the ordinary best. -/
def Split (s : Vacancy.Trial) (W B r Z δ η : ℝ) : Prop :=
  ∀ opt ∈ sixOptions, ∀ J p i q a, s.Runs opt J p i q a →
    s.best J - B ≤ a → AtCut s.o p i q W →
    ∀ c, IsLayer none c → |time c| ≤ 8*r →
      let x := if time c ≤ 0 then p.site (s.place c) else q.site (s.place c)
      let y := if time c ≤ 0 then p.finish else q.start
      |(x:ℝ)-y| ≤ Z*W ∧ (|time c| ≤ δ*r → |(x:ℝ)-y| ≤ η*W)

/-- Part 3 for ordinary paths visiting a window about the rounded
origin. Test every subinterval, even at zero duration. -/
def Long (d : Data) (n : Counts) (z : Cut) (v W B r K Z δ η : ℝ) : Prop :=
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ p, d.nearWinner n A B p →
    (∃ c, band d z.1 (9*r) c ∧ |(p.site c:ℝ)-z.2| ≤ K*W) →
    confined d p z.1 (56*r) z.2 (Z*W) ∧
    ∀ a b, band d z.1 (56*r) a → band d z.1 (56*r) b → a ≤ b →
      |cost v (p.restrict a b)| ≤ Z*B ∧
      (time b-time a ≤ δ*r → |(p.site b:ℝ)-p.site a| ≤ η*W)

/-- Parts 1 and 2 on ordinary layers. Connections require separated
times. The lower cost bound applies even to escaping paths. -/
def Short (Q : Box) (n : Counts) (v C : ℝ) : Prop :=
  ∀ a b x y, band Q.d Q.b.1 (22*Q.r) a → band Q.d Q.b.1 (22*Q.r) b →
    |((x:ℤ):ℝ)-Q.b.2| ≤ Q.D*Q.W+1 → |((y:ℤ):ℝ)-Q.b.2| ≤ Q.D*Q.W+1 →
    (3*Q.r ≤ time b-time a → Q.link n v C a x b y) ∧
    ∀ p, path n a b p → p.start = x → p.finish = y → -(C*Q.B) ≤ cost v p

def Ready (d : Data) (z : Cut) (r : ℝ) : Prop :=
  58*r ≤ z.1 ∧ z.1+58*r ≤ d.T ∧ (d.T:ℝ) ≤ d.n^(6:ℝ) ∧
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i, |(A.site i:ℝ)-z.2| ≤ d.n^(6:ℝ)

/-- An original clock event with a jointly measurable exception.
The cut is fixed for the probability bound. The same constants work
at any real origin, in particular integer ages. -/
def Original (S : Scales) (v ρ : ℝ) : Prop :=
  ∀ K e J : ℝ, 1 ≤ K → 0 < e → 0 < J →
    ∃ Z L : ℝ, 1 ≤ Z ∧ 0 < L ∧ ∀ D : ℝ, 1 ≤ D →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ δ n₀ : ℝ, 0 < δ ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n →
      ∃ F : Set (Cut × Ω), MeasurableSet F ∧
        (∀ z, P.real {ω | (z,ω) ∈ F} ≤ L*d.n^(-J)) ∧
        ∀ z ω, (z,ω) ∉ F → good (N ω) ∧ Most ρ d.n e fun j =>
          let r := radius j
          Ready d z r →
            ((trial d (N ω) z).Quiet →
              Split (trial d (N ω) z) (S.W r) (S.B r) r Z δ η) ∧
            Long d (N ω) z v (S.W r) (S.B r) r K Z δ η ∧
            Short (boxAt d S D z r) (N ω) v C

/-- Exponential moment of the number of failures for a family of
deterministic fillings with the same fresh record. No conditional
probability statement or restriction to a chosen witness. -/
def Filled (S : Scales) (v ρ : ℝ) : Prop :=
  ∀ D A : ℝ, 1 ≤ D → 0 < A →
    ∃ C n₀ : ℝ, 1 ≤ C ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → ∀ z : Cut,
      let I := scales ρ d.n
      ∃ F : ℕ → Set (Ω × Ω), (∀ j ∈ I, MeasurableSet (F j)) ∧
        (∫⁻ x, ENNReal.ofReal (Real.exp (A*((I.filter fun j => x ∈ F j).card:ℝ)))
          ∂(P.prod P)) ≤ ENNReal.ofReal (Real.exp I.card) ∧
        ∀ j ∈ I, Ready d z (radius j) → ∀ ω y, (ω,y) ∉ F j →
          let Q := boxAt d S D z (radius j)
          Q.Fresh (N ω) (N y) ∧ (∃ m, Q.Filled (N ω) (N y) m) ∧
            ∀ m, Q.Filled (N ω) (N y) m → Short Q m v C

end AnchorShell

def AnchorShells : Prop :=
  ∀ g S, Cuts.Speed.{u} g → Scales.Physical S g → ∀ ρ ∈ Ioo (0:ℝ) (1/2),
    AnchorShell.Original.{u} S (g 0) ρ ∧ AnchorShell.Filled.{u} S (g 0) ρ

end TetrominoDeposition.Sh
