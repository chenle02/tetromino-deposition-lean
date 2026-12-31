/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapters 16 and 20. The path
clauses adapt Shells.Variables.Paths and Target. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsTarget
public import TetrominoDeposition.Shells.Variables.Target

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Swaps

open Shells
open Shells.Variables (Scales nearTime nearSite Visit Separated KeepsCut ordinary OnGood
  Readers assign sampled LocalTests Exponential Rare Frequency)
open Graphical (Counts Clocks)
open Cell (AxisZ Copies)

/-- Only observations in the given box in time are tested. The
positions are absolute and the cost is that of the restricted history.
Zero duration does not exclude a change of layer. -/
def Controlled (p : History) (o : ZeroOption) (v T R C δ η : ℝ) : Prop :=
  (∀ a, p.On o a → nearTime T a → nearSite R (p.site a)) ∧
  ∀ a b, p.On o a → p.On o b → a ≤ b → nearTime T a → nearTime T b →
    |Upright.cost v (p.restrict a b)| ≤ C ∧
    (time b - time a ≤ δ → |(p.site b : ℝ) - p.site a| ≤ η)

/-- Part 1. T,K,A are the time radius, site radius and cost allowance.
L is a common polynomial bound. δ,η are in rescaled units. -/
def BoundedPaths (X : AxisZ) (o : ZeroOption) (v r w b T K A L δ η : ℝ) : Prop :=
  ∀ p : History, p.Valid X o → nearTime (T*r) p.first → nearTime (T*r) p.last →
    (nearSite (K*w) p.start ∨ nearSite (K*w) p.finish) →
    -(L*b) ≤ Upright.cost v p ∧
    (p.duration ≤ δ*r → -(η*b) ≤ Upright.cost v p) ∧
    (Upright.cost v p ≤ A*b → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w))

/-- A missing connection cannot certify a finite bound. -/
def Minimum (P : History → Prop) (v m : ℝ) : Prop :=
  ∃ p, P p ∧ Upright.cost v p = m ∧ ∀ q, P q → m ≤ Upright.cost v q

/-- Part 2. Least costs must be finite and attained. The same o applies
on both intervals. In the ordinary case there is no cut condition. -/
def Connections (X : AxisZ) (o : ZeroOption) (v r w b T K gap L δ η : ℝ) : Prop :=
  ∀ a c i y, Separated o r w T K gap a c i y →
    (∃ m : ℝ, Minimum (Endpoints X o a c i y) v m ∧ |m| ≤ L*b) ∧
    (KeepsCut o a c → ∀ a' c' i' y', Separated o r w T K gap a' c' i' y' →
      KeepsCut o a' c' → |time a - time a'| ≤ δ*r → |time c - time c'| ≤ δ*r →
      |(i : ℝ) - i'| ≤ δ*w → |(y : ℝ) - y'| ≤ δ*w →
      ∀ m m' : ℝ, Minimum (Endpoints X o a c i y) v m →
        Minimum (Endpoints X o a' c' i' y') v m' → |m-m'| ≤ η*b)

/-- First fix h, then take n large. Excursion is from the given site. -/
def Returns (X : AxisZ) (o : ZeroOption) (v r w b K h η : ℝ) : Prop :=
  ∀ i, nearSite (K*w) i → ∀ a c, IsLayer o a → IsLayer o c →
    time a = -(h*r) → time c = h*r →
    ∃ p, Endpoints X o a c i i p ∧ |Upright.cost v p| ≤ η*b ∧
      p.Confined o (siteWindow i (η*w))

/-- Read the ordinary maximum in the same assignment. Both scores
include the offer at the chosen start. An option can beat the maximum. -/
def Competes (X : AxisZ) (o : ZeroOption) (f : Price) (b : ℝ) (p : History) : Prop :=
  p.Valid X o ∧ ∃ m s : ℝ,
    IsGreatest {a | ∃ q : History, q.Across X none (ordinary p.first) (ordinary p.last) ∧
      Upright.scored f q a} m ∧ Upright.scored f p s ∧ m - b ≤ s

/-- Part 3. Taking the larger of two fixed time radii covers a visit
in one bounded window and conclusions in another. -/
def LongPaths (X : AxisZ) (o : ZeroOption) (v r w b T K L δ η R : ℝ) : Prop :=
  ∀ (m : ℕ) (site : Fin m → ℤ) (offer : Fin m → ℝ), (∀ k, nearSite R (site k)) →
    ∀ p : History, r ≤ p.duration → p.duration ≤ R →
      time p.first ≤ 0 → 0 ≤ time p.last → Competes X o (Free site offer) b p →
      Visit p o (T*r) (K*w) → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w)

/-- Spatial bounds K and allowances A can be enlarged to at least one.
The polynomial is chosen before K,A and before the continuity tolerance.
The second threshold may depend on the fixed return time h. -/
def PathBounds (B : ℝ → ℝ) (v : ℝ) (U : Readers) (G : ℝ → Set Copies)
    (ρ d e P : ℝ) : Prop :=
  ∀ Z T gap : ℝ, 1 ≤ Z → 1 ≤ T → 0 < gap →
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    ∀ K A : ℝ, 1 ≤ K → 1 ≤ A →
      let L := C * (1+K+A)^k
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        (∀ᶠ n : ℝ in atTop, OnGood B U G ρ Z d e n fun X o r w b =>
          BoundedPaths X o v r w b T K A L δ η ∧
          Connections X o v r w b T K gap L δ η ∧
          LongPaths X o v r w b T K L δ η (n ^ P)) ∧
        ∀ h : ℝ, 0 < h → h ≤ δ →
          ∀ᶠ n : ℝ in atTop, OnGood B U G ρ Z d e n fun X o r w b =>
            Returns X o v r w b K h η

/-- A fixed list of swaps preserves the joint law. The path assertions
are pulled back to samples of four independent clock records using G.
This avoids a measurability assumption on path regularity in Copies. -/
def Laws.{u} (B : ℝ → ℝ) (U : Readers) (G : ℝ → Set Copies) (ρ d e : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let f := Cell.stored N (fun _ => full)
    let Q := P.map f
    let μ := Q.prod Q
    let M := μ.prod μ
    (∀ D, 1 ≤ D → ∀ L : List ℕ, MeasurePreserving (assign B D L) M M) ∧
    LocalTests B M U ∧ Exponential M U ∧ Rare M U ρ ∧ Frequency M U ρ d e ∧
    ∀ D, 1 ≤ D → ∀ᵐ w ∂(P.prod P).prod (P.prod P), sampled f w ∈ G D

/-- One family for every window, both copies and all choices of exchanges
through the tested radius. Cylinder width is a parameter of U and G. -/
def Estimates.{u} (S : Scales) (v : ℝ) : Prop :=
  ∀ d e P : ℝ, 0 < d → d < e → e < P →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ (U : Readers) (G : ℝ → Set Copies),
        Laws.{u} S.B U G ρ d e ∧ PathBounds S.B v U G ρ d e P

end TetrominoDeposition.Sh.Upright.Swaps

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

/-- Ordinary slab estimates and the supporting slopes suffice as inputs.
The simultaneous assertions after exchanges are part of the conclusion. -/
def UprightShells.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), Dual.Standing S g → 0 ≤ g 0 →
    Upright.SupportBounds S g → Upright.SlabCosts.{u} S g →
    Upright.Swaps.Estimates.{u} S (g 0)

end TetrominoDeposition.Sh
