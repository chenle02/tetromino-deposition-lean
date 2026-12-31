/-
Le Chen. Common original-clock specialization of P:sh-meetings IV.2. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Shells.Variables.Frequency

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (Scales indices radius)

universe u

namespace CommonShell

/-- Both faces, including the initial and terminal faces of the slab. -/
def Window (d : Data) (z : Cut) (R : ℝ) (a : Layer) : Prop :=
  band d z.1 R a ∧ pre d.T ≤ a ∧ a ≤ post 0

/-- One deterministic origin in the slab. Translate the starts before
applying the polynomial bound. -/
def Ready (d : Data) (z : Cut) (r H : ℝ) : Prop :=
  z.1 ∈ Icc 0 (d.T : ℝ) ∧ r ≤ d.T ∧ (d.T : ℝ) ≤ d.n ^ H ∧
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i, |(A.site i:ℝ)-z.2| ≤ d.n ^ H

/-- Part 3, for a path with a visit in a smaller time window. -/
def Long (d : Data) (m : Counts) (z : Cut) (v W B r K Z δ η : ℝ) : Prop :=
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ p, d.nearWinner m A B p →
    (∃ c, Window d z (9*r) c ∧ |(p.site c:ℝ)-z.2| ≤ K*W) →
      (∀ c, Window d z (56*r) c → |(p.site c:ℝ)-z.2| ≤ Z*W) ∧
      ∀ a b, Window d z (56*r) a → Window d z (56*r) b → a ≤ b →
        |cost v (p.restrict a b)| ≤ Z*B ∧
        (time b-time a ≤ δ*r → |(p.site b:ℝ)-p.site a| ≤ η*W)

/-- Parts 1 and 2. Only the upper estimate requires separation.
The lower estimate includes every path with the given endpoints. -/
def Short (d : Data) (m : Counts) (z : Cut) (v W B r D C : ℝ) : Prop :=
  ∀ a b x y, Window d z (56*r) a → Window d z (56*r) b →
    |((x:ℤ):ℝ)-z.2| ≤ D*W → |((y:ℤ):ℝ)-z.2| ≤ D*W →
    (r ≤ time b-time a →
      ∃ p, path m a b p ∧ p.start = x ∧ p.finish = y ∧ cost v p ≤ C*B ∧
        p.Confined none {i | |(i:ℝ)-z.2| ≤ C*W}) ∧
    ∀ p, path m a b p → p.start = x → p.finish = y → -(C*B) ≤ cost v p

/-- The same exceptional set and failed radii for the three conclusions. The option clause uses an
interior cut, as. -/
def Tests (d : Data) (m : Counts) (z : Cut) (S : Scales)
    (v r H K Z D C δ η : ℝ) : Prop :=
  Ready d z r H →
    (58*r ≤ z.1 → z.1+58*r ≤ d.T → (trial d m z).Quiet →
      AnchorShell.Split (trial d m z) (S.W r) (S.B r) r Z δ η) ∧
    Long d m z v (S.W r) (S.B r) r K Z δ η ∧
    Short d m z v (S.W r) (S.B r) r D C

/-- Choose the motion bound before enlarging the connection radius.
The exceptional set is jointly measurable, with a bound at each fixed cut. -/
def Original (S : Scales) (v d₁ d₂ H : ℝ) : Prop :=
  ∀ K e J : ℝ, 1 ≤ K → 0 < e → 0 < J →
    ∃ Z L : ℝ, 1 ≤ Z ∧ 0 < L ∧ ∀ D : ℝ, 1 ≤ D →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ δ n₀ : ℝ, 0 < δ ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n →
      ∃ F : Set (Cut × Ω), MeasurableSet F ∧
        (∀ z, P.real {ω | (z,ω) ∈ F} ≤ L*d.n^(-J)) ∧
        ∀ z ω, (z,ω) ∉ F → good (N ω) ∧
          let I := indices d₁ d₂ d.n
          I.Nonempty ∧ ((I.filter fun j =>
            ¬ Tests d (N ω) z S v (radius j) H K Z D C δ η).card : ℝ) ≤ e * I.card

end CommonShell

def CommonShells : Prop :=
  ∀ g S, Cuts.Speed.{u} g → Scales.Physical S g →
    ∀ d₁ d₂ H : ℝ, 0 < d₁ → d₁ < d₂ → d₂ < H →
      CommonShell.Original.{u} S (g 0) d₁ d₂ H

end TetrominoDeposition.Sh
