/-
Le Chen. Statements only: sizes, gradients and the two witnesses at a
cut, with constants that do not depend on the fraction. Book, Chapter 19: E:mix-21 as used in
L:mix-cuts Step 1, L:mix-a15 (E:mix-23), L:mix-witness.
-/
module

public import TetrominoDeposition.Mix.CoverMotionTarget
public import TetrominoDeposition.Exchange.PriceIdentitiesParamTarget
public import TetrominoDeposition.Exchange.WitnessTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

variable {S : Type*} [MeasurableSpace S]

/-- The list lies to the left of the single site, and all starts lie in [-T,T]. The offers are
arbitrary. -/
def StartsIn (T : ℝ) (l : Ordered.Offers) : Prop :=
  |(l.j : ℝ)| ≤ T ∧ ∀ k, l.site k < l.j ∧ |(l.site k : ℝ)| ≤ T

/-- The raw sizes, in place of the number of all launches. T is the sticky horizon and
R = T + y. Off an event of probability at most 300 (1+R) exp(-3R), every site reached from the
starts lies in [-31R,31R], and every centred free continuation from a site of [-32R-5,32R+5] is
at most 50R in absolute value, at all ages up to T. The constants are absolute. -/
def CutSizes.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T y : ℝ), 0 ≤ T → 0 ≤ y → 1 ≤ T + y →
    ∀ l : Ordered.Offers, StartsIn T l →
      X.law.real {ω | ¬ (PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤
            31 * (T + y) ∧
          ∀ s ∈ Icc 0 T, ∀ x : ℤ, |(x : ℝ)| ≤ 32 * (T + y) + 5 →
            |X.score 0 s 0 x ω| ≤ 50 * (T + y))} ≤
        300 * (1 + (T + y)) * Real.exp (-3 * (T + y))

/-- L:mix-a15 with E:mix-23, the exponentials of its error joined to one. At every age up to the
sticky horizon T the free continuations at sites at most three apart differ by at most 90 w. -/
def CutGradients.{v} : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T C₅ : ℝ) (w : ℕ),
      0 ≤ T → 1 ≤ C₅ → 16 ≤ w →
      X.law.real {ω | ¬ ∀ s ∈ Icc 0 T, ∀ x x' : ℤ, |(x : ℝ)| ≤ C₅ * T + 5 → |x' - x| ≤ 3 →
          |X.score 0 s 0 x' ω - X.score 0 s 0 x ω| ≤ 90 * w} ≤
        C * (T + 1) * (C₅ * T + 9) * Real.exp (-c * w)

/-- P_o of the book in sticky height: 2d plus the largest difference of the free continuation at
z to the sites at most two away. The physical age is r. -/
def cutRange (X : Diagram S) (ω : S) (r : Graphical.Time) (z : ℤ) : ℝ :=
  let H := fun y => WithBot.unbotD 0 (PriceSample.hMax (X.N ω) (X.B ω) r y)
  2 * X.d + (Finset.Icc (z-2) (z+2)).sup' ⟨z, by simp⟩ fun y => X.d * |H y - H z|

/-- The cap log^D(2+N) for the slack. N = α hor n is the sticky horizon, and one unit of height
is 1/√α physical units. -/
def stickySlack (α : ℝ) (hor : ℕ → ℝ) (n : ℕ) (D : ℝ) : ℝ :=
  Real.log (2 + α * hor n) ^ D / Real.sqrt α

/-- The same cap for the distance of two sites. Space is not scaled. -/
def stickySites (α : ℝ) (hor : ℕ → ℝ) (n : ℕ) (D : ℝ) : ℝ :=
  Real.log (2 + α * hor n) ^ D

/-- The family of unit D1 at the caps of the book, with cells of sticky length one. W and g only
restrict the lists. They do not enter the samples and are set to zero. -/
def stickyFamily (X : Diagram S) (hor : ℕ → ℝ) (good : Set S) : PFamily S :=
  priceFamilyP X.N X.B X.α hor 0 0 (stickySlack X.α hor) (stickySites X.α hor) (X.α : ℝ)⁻¹ good

/-- L:mix-witness, first part. At almost every cut the sticky price is at most 16 P_o^2, and a cut
with weight is within one site of a reached site. No event is excluded. -/
def CutPrice.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
    GoodSetP X.law X.N X.B hor good →
    ∀ (n : ℕ) (l : Ordered.Offers), (∀ k, l.site k < l.j) →
      let F := stickyFamily X hor good
      let s := F.sample n l
      ∀ᵐ ω ∂X.law, ∀ᵐ o ∂F.ν n,
        X.α * s.price o ω ≤ 16 * cutRange X ω (hor n - o.1).toNNReal o.2 ^ 2 ∧
          s.meeting o ω ≤ 2 ∧
          (0 < s.weight o ω → |(o.2 : ℝ)| ≤ s.reach ω + 1)

/-- L:mix-witness, second part. Here R = log^3(2+n), and the sticky horizon N = α hor n lies
between n and n^C₀. The threshold n₀ depends on C₀ and J alone. Off an event of probability
n^(-J), at almost every cut with weight: the sticky price is at most 16 (2+R)^2; for D ≥ 4 the
cell of the cut is counted; truncation at L ≥ 5R+5 has no effect; and there are two paths, one
for each list, through z and z+1, with disjoint prefixes and slacks at most 5R+5. -/
def CutWitness.{v} : Prop :=
  ∀ C₀ J : ℝ, 1 ≤ C₀ → 0 < J → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
      GoodSetP X.law X.N X.B hor good →
      ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ X.α * hor n → X.α * hor n ≤ (n : ℝ) ^ C₀ →
        ∀ l : Ordered.Offers, StartsIn (X.α * hor n) l →
          let F := stickyFamily X hor good
          let s := F.sample n l
          let R := Real.log (2 + n) ^ 3
          X.law.real {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < s.weight o ω →
            X.α * s.price o ω ≤ 16 * (2 + R) ^ 2 ∧
            (∀ D : ℝ, 4 ≤ D → ((⌊X.α * o.1⌋, o.2), ω) ∈ s.counted D) ∧
            (∀ L : ℝ, 5 * R + 5 ≤ L → s.capped (L / X.d) o ω = s.price o ω) ∧
            PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * R + 5) / X.d)} ≤
            (n : ℝ) ^ (-J)

/-- Unit D2. The motion bound of unit A4 is the only input, for the gradients. The bound for
subintervals (`RedrawBound`) is proved and is not an input. -/
def CutEstimatesSupply.{v} : Prop :=
  CutSizes.{v} ∧ CutPrice.{v} ∧
    (UniformMotionPlain.{v} → CutGradients.{v} ∧ CutWitness.{v})

end TetrominoDeposition.Mix
