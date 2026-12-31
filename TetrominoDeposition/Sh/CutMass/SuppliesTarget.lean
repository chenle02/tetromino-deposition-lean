/- Le Chen. B2–B4. Upstream estimates. -/
module

public import TetrominoDeposition.Sh.CutMass.PartsTarget
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Supply

/-- Square A1, D. Only displacement in a prefix is needed. Take K = 1, spatial origin zero, a free
end on the last face of the slab, and compare with every path from the same start. H encloses
shorter pieces. -/
def FreeMotion : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∃ C p L : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ L ∧ p < L * (1 - 2*S.b) ∧
      ∀ T : Time, S.t₀ ≤ T → ∀ y : ℝ, 1 ≤ y →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * Real.exp (-y) ∧
            ∀ ω ∈ E, ∀ D s : ℝ, 1 ≤ D → S.t₀ ≤ s →
              let l := y + Real.log (2 + (T : ℝ)/s) + Real.log (2+D)
              C * l ^ L ≤ s →
              ∀ a : Layer, Span (pre T) a → Span a (post 0) →
                ∀ H ∈ Icc s (time (post 0) - time a), ∀ q : History,
                  path (N ω) a (post 0) q → |(q.start : ℝ)| ≤ D * S.W T →
                  (∀ r, path (N ω) a (post 0) r → r.start = q.start →
                    pay r ≤ pay q + S.B s) →
                  ∀ c, Span a c → Span c (post 0) → time c - time a ≤ H →
                    |(q.site c : ℝ) - q.start| ≤ C * S.W H * l ^ p

/-- V.4, D. One site for all lists and offers. Only the middle piece can be changed. No price is
lost. -/
def ThroughSite (S : Scales) (T : Time) (κ ε : ℝ) (m : Counts) : Prop :=
  let face := fun t : ℝ => pre (T - t.toNNReal)
  let l := face (2*(T : ℝ)/5)
  let c := face (9*(T : ℝ)/20)
  let h := face (49*(T : ℝ)/100)
  ∃ z : ℤ, ∀ A : Sources, (∀ i, |(A.site i : ℝ)| ≤ S.W ((T : ℝ) ^ (1-κ))) →
    (∀ p, extreme m A (pre T) (post 0) true p → p.site c = z) ∧
    ∀ p, path m (pre T) (post 0) p →
      (∃ v, fromList A p v ∧ Vacancy.maximum m T A - v ∈ Icc 0 ((T : ℝ) ^ ε)) →
      ∃ q, path m (pre T) (post 0) q ∧ q.start = p.start ∧ q.site c = z ∧
        pay p ≤ pay q ∧ q.restrict (pre T) l = p.restrict (pre T) l ∧
        q.restrict h (post 0) = p.restrict h (post 0)

def CommonSite : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ κ ∈ Ioo (0 : ℝ) (1/2), ∃ ε γ C T₀ : ℝ, 0 < ε ∧ 0 < γ ∧ 0 < C ∧ 1 ≤ T₀ ∧
      ∀ T : Time, T₀ ≤ T →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * (T : ℝ) ^ (-γ) ∧
            ∀ ω ∈ E, ThroughSite S T κ ε (N ω)

/-- IV.2, D. At one deterministic origin, apply the motion and cost test to individual paths
visiting its window. The two connection tests are uniform in both endpoint sites. -/
def LocalBounds (S : Scales) (d : Data) (m : Counts) (v Z K r : ℝ) (ix : Index) : Prop :=
  let z := centre S r ix
  let l := atLayer d (z.1-2*r) false
  let h := atLayer d (z.1+2*r) false
  0 ≤ z.1-8*r → z.1+8*r ≤ d.T →
    (∀ A ∈ ({d.A,d.right} : Set Sources), ∀ q, d.nearWinner m A (S.B r) q →
      (∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1), t ∈ Ioo 0 (d.T : ℝ) ∧
        ∃ e, |(q.site (atLayer d t e) : ℝ) - ix.2| ≤ S.W r) →
      (∀ t ∈ Icc (z.1-8*r) (z.1+8*r), ∀ e,
        |(q.site (atLayer d t e) : ℝ) - z.2| ≤ Z * S.W r) ∧
      |pay (q.restrict l h) - v * (4*r)| ≤ Z * S.B r) ∧
    ∀ t ∈ Icc z.1 (z.1+r), ∀ e, ∀ k i : ℤ,
      |(k : ℝ) - z.2| ≤ Z * S.W r → |(i : ℝ) - z.2| ≤ 4 * S.W r →
      Connect m v (K * S.W r) (K * S.B r) z.2 l (atLayer d t e) k i ∧
      Connect m v (K * S.W r) (K * S.B r) z.2 (atLayer d t e) h i k

/-- Original assignment, with an exceptional event for one fixed origin. -/
def OriginShells : Prop := ForModel.{u} fun g S C₀ c₀ =>
  ∀ C₅ d₁ d₂ J : ℝ, 1 ≤ C₅ → 0 < d₁ → d₁ < d₂ → d₂ < 1/2 → 0 < J →
    ∃ Z K : ℝ, 1 ≤ Z ∧ Z ≤ K ∧ 10 ≤ K ∧
      Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
        ∀ ix ∈ band d C₅, ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
          ∀ ω ∈ E, Frequent (levels d.n d₁ d₂) fun j =>
            LocalBounds S d (N ω) (g 0) Z K (radius j) ix

abbrev Point := ℝ × ℤ

def Inside (d : Data) (r : ℝ) (z : Point) : Prop :=
  0 ≤ z.1 - 8*r ∧ z.1 + 8*r ≤ d.T

/-- A4, D. Arbitrary centre in the slab. -/
def Candidate (S : Scales) (d : Data) (m : Counts) (v K r : ℝ) (z : Point) : Prop :=
  let c := atLayer d (z.1-2*r) false
  Inside d r z ∧ ∃ p q, AtCentre S d m v K r z.1 z.2 d.A p ∧
    AtCentre S d m v K r z.1 z.2 d.right q ∧
    (p.restrict (pre d.T) c).Apart (q.restrict (pre d.T) c) none

/-- One unit of separation in at least one scaled coordinate. -/
def Spaced (S : Scales) (r : ℝ) (F : Finset Point) : Prop :=
  (F : Set Point).Pairwise fun z w =>
    r ≤ |z.1 - w.1| ∨ S.W r ≤ |(z.2 : ℝ) - w.2|

/-- A4 at D and strip locality at D. Retain only the unconditional integer moments for
deterministic offers and the joint failure bound on disjoint strips. Each centre has the same
test in every finite family. The moment here counts distinct centres. -/
def PackedTests : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Speed.{u} g → S.Physical g →
    ∀ K : ℝ, 10 ≤ K → ∀ p : ℕ, 1 ≤ p → ∀ ξ : ℝ, 0 < ξ →
      ∃ r₀ M : ℝ, 1 ≤ r₀ ∧ 0 < M ∧ ∀ d : Data,
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∃ G : ℕ → Point → Set Ω, (∀ j z, MeasurableSet (G j z)) ∧
            (∀ (I : Finset ℕ) (z : ℕ → Point),
              (∀ j ∈ I, r₀ ≤ radius j ∧ Inside d (radius j) (z j)) →
              (I : Set ℕ).Pairwise (fun i j =>
                Disjoint (Icc (z i).1 ((z i).1 + radius i))
                  (Icc (z j).1 ((z j).1 + radius j))) →
              P.real {ω | ∀ j ∈ I, ω ∉ G j (z j)} ≤ ξ ^ I.card) ∧
            ∀ j, r₀ ≤ radius j → ∀ F : Finset Point,
              (∀ z ∈ F, Inside d (radius j) z) → Spaced S (radius j) F →
              Bound P (fun ω => ((F.filter fun z =>
                Candidate S d (N ω) (g 0) K (radius j) z ∧ ω ∈ G j z).card : ℝ)) p M

end Supply

def EarlyFromMotion : Prop := Supply.FreeMotion.{u} → EarlyMotion.{u}
def GradientsFromMotion : Prop := Supply.FreeMotion.{u} → Gradients.{u}
def RoutingFromSite : Prop := Supply.CommonSite.{u} → CommonRouting.{u}
def CoverFromShells : Prop := Supply.OriginShells.{u} → ShellCover.{u}
def CountsFromTests : Prop := Supply.PackedTests.{u} → TestedCounts.{u}

end TetrominoDeposition.Sh.Cuts.Parts
