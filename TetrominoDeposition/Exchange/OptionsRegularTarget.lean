/-
Le Chen. The join of S1 with the replacement of the interior. At a radius which passes
the tests, both systems of the pair have the estimates used by the units M6 to M8, with
constants that do not depend on the size. Book, Chapter 16. A lemma of the proof of P:tt-many,
not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsClauses
public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells.Variables

/-- `PathBounds` is used at A = 1 for the connections and then at A = 6 L' for the paths,
both with T = 16 and gap 3, and once more with T = 52 for the long paths. The first part is
at the centre (a,y) and the radius 6 r, by `RecentreSupply`; the bound 4 r on a leaves room
for the grid of centres. The constants C and Λ come before the modulus η. -/
def RegularSupply : Prop :=
  ∀ (S : Scales) (f : ℝ → ℝ) (v ρ d e p : ℝ) (U : Readers) (G : ℝ → Set Cell.Copies),
    S.Physical f → 0 < d → PathBounds S.B v U G ρ d e p →
    ∀ Z K k K₀ : ℝ, 1 ≤ Z → 4 ≤ K → 0 ≤ k → 1 ≤ K₀ →
      ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n : ℝ in atTop, ∀ D, 1 ≤ D → ∀ j : ℕ, n^d ≤ radius j → radius j ≤ n^e →
          ∀ z ∈ G D, z ∈ good U ρ Z D j → ∀ i : Bool,
            let r := radius j
            (∀ (X₁ : AxisZ) (a : ℝ) (y : ℤ), SeenFrom a y X₁ (side i z) →
              |a| ≤ 4*r → |(y:ℝ)| ≤ k*S.W r →
              Scale v (6*r) (S.W (6*r)) (S.B (6*r)) K C X₁) ∧
            LongPaths (side i z) none v r (S.W r) (S.B r) 52 K₀ Λ δ η (n^p)

end TetrominoDeposition.Exchange
