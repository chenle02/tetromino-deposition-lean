/-
Le Chen. Repeated certificates: the largest cost along a path. Book, Chapter 16
(L:tt-repeat). The comparison of certificates, (L:tt-certs), is Cell.certificateComparison.
-/
module

public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales)

/-- The greatest cost on a subpath of p is at most r. The empty subpath has
cost zero, so r is nonnegative. -/
def PeakAtMost (v r : ℝ) (p : History) : Prop :=
  0 ≤ r ∧ ∀ a b, p.On none a → p.On none b → a ≤ b → (p.restrict a b).cost v ≤ r

/-- Some connection in duration s from A to B has greatest subcost at most r. -/
def Joined (v a s r : ℝ) (A B : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a s X p ∧ p.start ∈ A ∧ p.finish ∈ B ∧ PeakAtMost v r p

/-- The same with the path confined to the testing interval J. -/
def JoinedIn (v a s r : ℝ) (A B J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a s X p ∧ p.start ∈ A ∧ p.finish ∈ B ∧
    p.Confined none J ∧ PeakAtMost v r p

/-- L:tt-repeat. The constant C depends on k only, not on η. The threshold on s
is uniform in the time a, the centre z and the sets. -/
def Repeated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, S.t₀ ≤ s₁ ∧
      ∀ s : ℝ, s₁ ≤ s → ∀ (a z : ℝ) (A B J : Set ℤ), A.Nonempty → B.Nonempty →
        A ⊆ siteWindow z (D*S.W s) → B ⊆ siteWindow z (D*S.W s) →
        J.OrdConnected → A ⊆ J → B ⊆ J → J ⊆ siteWindow z (D'*S.W s) →
        P.real {ω | ¬ Joined v a s (C*(η*S.B s)) A B (f ω)} ≤
          P.real {ω | ¬ JoinedIn v a s (η*S.B s) A B J (f ω)} ^ k + ε

/-- H10. The only estimate assumed is the cost comparison P:tt-cost on the same
clocks, with the same velocity and scale. -/
def RepeatSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Interior.Costs (P.prod P) f S v →
        Repeated (P.prod P) f S (v 0)

end TetrominoDeposition.Shells
