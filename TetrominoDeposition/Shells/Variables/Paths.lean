/-
Le Chen. Window estimates in physical units. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Frequency

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies)

def nearTime (T : ℝ) (a : Layer) : Prop := |time a| ≤ T
def nearSite (R : ℝ) (i : ℤ) : Prop := |(i : ℝ)| ≤ R

/-- Only observations in the given box in time are tested. The
positions are absolute and the cost is that of the restricted history.
Zero duration does not exclude a change of layer. -/
def Controlled (p : History) (o : ZeroOption) (v T R C δ η : ℝ) : Prop :=
  (∀ a, p.On o a → nearTime T a → nearSite R (p.site a)) ∧
  ∀ a b, p.On o a → p.On o b → a ≤ b → nearTime T a → nearTime T b →
    |(p.restrict a b).cost v| ≤ C ∧
    (time b - time a ≤ δ → |(p.site b : ℝ) - p.site a| ≤ η)

def Visit (p : History) (o : ZeroOption) (T R : ℝ) : Prop :=
  ∃ a, p.On o a ∧ nearTime T a ∧ nearSite R (p.site a)

/-- Part 1. T,K,A are the time radius, site radius and cost allowance.
L is a common polynomial bound. δ,η are in rescaled units. -/
def BoundedPaths (X : AxisZ) (o : ZeroOption) (v r w b T K A L δ η : ℝ) : Prop :=
  ∀ p : History, p.Valid X o → nearTime (T*r) p.first → nearTime (T*r) p.last →
    (nearSite (K*w) p.start ∨ nearSite (K*w) p.finish) →
    -(L*b) ≤ p.cost v ∧
    (p.duration ≤ δ*r → -(η*b) ≤ p.cost v) ∧
    (p.cost v ≤ A*b → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w))

def Separated (o : ZeroOption) (r w T K gap : ℝ) (a b : Layer) (i y : ℤ) : Prop :=
  IsLayer o a ∧ IsLayer o b ∧ nearTime (T*r) a ∧ nearTime (T*r) b ∧
    gap*r ≤ time b - time a ∧ nearSite (K*w) i ∧ nearSite (K*w) y

def KeepsCut (o : ZeroOption) (a b : Layer) : Prop :=
  o = none ∨ (time a ≤ 0 ∧ 0 ≤ time b)

/-- Part 2. Least costs must be finite and attained. The same o applies
on both intervals. In the ordinary case there is no cut condition. -/
def Connections (X : AxisZ) (o : ZeroOption) (v r w b T K gap L δ η : ℝ) : Prop :=
  ∀ a c i y, Separated o r w T K gap a c i y →
    (∃ m : ℝ, LeastCost (Endpoints X o a c i y) v ↑m ∧ |m| ≤ L*b) ∧
    (KeepsCut o a c → ∀ a' c' i' y', Separated o r w T K gap a' c' i' y' →
      KeepsCut o a' c' → |time a - time a'| ≤ δ*r → |time c - time c'| ≤ δ*r →
      |(i : ℝ) - i'| ≤ δ*w → |(y : ℝ) - y'| ≤ δ*w →
      ∀ m m' : ℝ, LeastCost (Endpoints X o a c i y) v ↑m →
        LeastCost (Endpoints X o a' c' i' y') v ↑m' → |m-m'| ≤ η*b)

/-- First fix h, then take n large. Excursion is from the given site. -/
def Returns (X : AxisZ) (o : ZeroOption) (v r w b K h η : ℝ) : Prop :=
  ∀ i, nearSite (K*w) i → ∀ a c, IsLayer o a → IsLayer o c →
    time a = -(h*r) → time c = h*r →
    ∃ p, Endpoints X o a c i i p ∧ |p.cost v| ≤ η*b ∧
      p.Confined o (siteWindow i (η*w))

/-- Erasing the option identifies its middle layer with the ordinary
cut. Both outer layers keep their original convention. -/
def ordinary (a : Layer) : Layer := if a = between then before 0 else a

/-- Compare the offered score, in the given assignment, with its
ordinary free-end maximum. No upper constraint on the option score. -/
def Competes (X : AxisZ) (o : ZeroOption) (f : Price) (b : ℝ) (p : History) : Prop :=
  ∃ m s : ℝ, Maximum (fun q => q.Across X none (ordinary p.first) (ordinary p.last)) f ↑m ∧
    Scores (fun q => q.Across X o p.first p.last) f p s ∧ m - b ≤ s

/-- Part 3. Taking the larger of two fixed time radii covers a visit
in one bounded window and conclusions in another. -/
def LongPaths (X : AxisZ) (o : ZeroOption) (v r w b T K L δ η R : ℝ) : Prop :=
  ∀ (m : ℕ) (site : Fin m → ℤ) (offer : Fin m → ℝ), (∀ k, nearSite R (site k)) →
    ∀ p : History, r ≤ p.duration → p.duration ≤ R →
      time p.first ≤ 0 → 0 ≤ time p.last → Competes X o (Free site offer) b p →
      Visit p o (T*r) (K*w) → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w)

/-- The same predicate is tested in both copies after every admissible
assignment, including [] and repeated exchanges, and for every option. -/
def OnGood (B : ℝ → ℝ) (U : Readers) (G : ℝ → Set Copies) (ρ Z d e n : ℝ)
    (P : AxisZ → ZeroOption → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ D, 1 ≤ D → ∀ j, n ^ d ≤ radius j → radius j ≤ n ^ e →
    ∀ z ∈ G D, z ∈ good U ρ Z D j →
      ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i o,
        P (side i (assign B D L z)) o (radius j) (width B (radius j)) (B (radius j))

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

end TetrominoDeposition.Shells.Variables
