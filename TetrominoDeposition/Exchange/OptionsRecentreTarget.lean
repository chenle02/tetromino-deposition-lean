/-
Le Chen. The join of M2 and M6. The count of radii uses one origin for all radii, the
rounded cut. The replacement of the interior uses the centre (U-3r,y) at the radius 6r. The
path estimates at the first give those at the second. Book, Chapter 16. Lemmas of the proof of
P:tt-many, not statements.
-/
module

public import TetrominoDeposition.Exchange.OptionsClauses
public import TetrominoDeposition.Exchange.OptionsWindowTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables

/-- X₁ is X₀ seen from (a,z). The units w, b are those of the radius r, and w', b' those of
6*r. The time range T of the estimates at the origin covers 12*r around a, so T = 15 is enough
for a = -3*r. The connections are chosen first, then A. -/
def RecentreSupply : Prop :=
  ∀ (X₀ X₁ : AxisZ) (v r w b w' b' m k T K K' gap A L L' δ η δ' η' a : ℝ) (z : ℤ),
    SeenFrom a z X₁ X₀ → 0 < r → 0 < w → 0 < b → 0 < δ → 0 < δ' → 0 ≤ L → 0 ≤ L' →
    w ≤ w' → w' ≤ m*w → b ≤ b' → b' ≤ m*b →
    |a| + 12*r ≤ T*r → |(z:ℝ)| ≤ k*w → 4 ≤ K' → K'*m + k ≤ K → gap ≤ 3 → m*L' ≤ A →
    BoundedPaths X₀ none v r w b T K A L δ η → Connections X₀ none v r w b T K gap L' δ' η' →
    Scale v (6*r) w' b' K' (L+L'+k) X₁

/-- The window at the cut itself, through the whole time range of the estimate. With T = 52
it contains the times up to 8*(6*r) around U-3*r. The estimate for long paths does not pass
to another centre: its paths contain the time zero of X₀. -/
def WideWindowSupply : Prop :=
  ∀ (X X₀ : AxisZ) (v N r W B T K Λ δ η M u h : ℝ) (y : ℤ) (l : Ordered.Offers),
    SeenFrom u y X₀ X → 0 < r → 0 ≤ T → 0 ≤ u → u ≤ N → r ≤ N → h ≤ B → N ≤ M →
    (∀ k, |(l.site k:ℝ)-y| ≤ M) → |(l.j:ℝ)-y| ≤ M →
    LongPaths X₀ none v r W B T K Λ δ η M →
    ∀ (j : Bool) (p : History), Contender (whole N X) (price (rewards l) j) h p →
      (∃ d, p.On none d ∧ |time d - u| ≤ T*r ∧ |(p.site d:ℝ)-y| ≤ K*W) →
      ∀ c, p.On none c → |time c - u| ≤ T*r → |(p.site c:ℝ)-y| ≤ Λ*W

end TetrominoDeposition.Exchange
