/-
Le Chen. The deterministic step of the change after the cut, on the paths
of the sticky layer. Book, Chapter 19, proof of L:mix-a19, "Recognizing the last contact".
Statement only. The good slab and the good new clocks are hypotheses here.

Ages run backwards along a path. The slab is the ages [a,b] and the sites within W of x₀. The cut
of the old contact is r, above the slab. The clocks and the noise change in the slab only.
-/
module

public import TetrominoDeposition.Mix.TouchTarget
public import TetrominoDeposition.Mix.RedrawRoute

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

/-- The best reward from the site x at age t down to age zero. With e = false the path starts just
before the age t. With e = true this is `pathRest`. -/
def layerBest (d : ℝ) (n : Counts) (w : Noise) (e : Bool) (t : Time) (x : ℤ) : ℝ :=
  sSup {q | ∃ (c : List ℤ) (i : ℤ), NoiseRoute d n w 0 e t x c i q}

/-- The best total M of the two sources at the price p. -/
def pathTop (d : ℝ) (n : Counts) (w : Noise) (T : Time) (m : ℕ) (p : ℝ) : ℝ :=
  max (pathRest d n w T 0) (p + pathRest d n w T m)

/-- The path (e,t,x,c,y,q) with cut a is at the site z at the age v, after the ring there if
there is one. -/
def Visits (d : ℝ) (n : Counts) (w : Noise) (a : Time) (e : Bool) (t : Time) (x : ℤ)
    (c : List ℤ) (y : ℤ) (q : ℝ) (v : Time) (z : ℤ) : Prop :=
  ∃ (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), c = c₁ ++ c₂ ∧ q = q₁ + q₂ ∧ a < v ∧ before e v t ∧
    NoiseRoute d n w v e t x c₁ z q₁ ∧ NoiseRoute d n w a true v z c₂ y q₂

/-- A path on a part of the slab that earns more than the speed g by at least G. -/
structure HighPiece (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (W g G : ℝ)
    (s : Time) (e : Bool) (t : Time) (x : ℤ) (c : List ℤ) (y : ℤ) (q : ℝ) : Prop where
  low : a ≤ s
  high : t ≤ b
  order : before e s t
  start : |(x:ℝ) - x₀| ≤ W
  stop : |(y:ℝ) - x₀| ≤ W
  route : NoiseRoute d n w s e t x c y q
  earns : g * ((t:ℝ) - s) + G ≤ q

/-- Two inputs that differ in the slab only: the same rings and the same increments of the noise
at the other sites and at the other ages. -/
def SameOutside (a b : Time) (x₀ : ℤ) (W : ℝ) (n n' : Counts) (w w' : Noise) : Prop :=
  (∀ (z : ℤ) (v : Time), W < |(z:ℝ) - x₀| ∨ v ≤ a ∨ b < v → (ring n z v ↔ ring n' z v)) ∧
    ∀ (z : ℤ) (s t : Time), s ≤ t → W < |(z:ℝ) - x₀| ∨ t ≤ a ∨ b ≤ s →
      w z t - w z s = w' z t - w' z s

/-- The good slab, on the old clocks. In both layers the best rewards are smooth in space with
slack h and in time at the rate C, on the sites within ρ of x₀. Any two sites within W are joined
in every part of length at least κ at the speed g, up to κ. -/
structure GoodSlab (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (ρ W h C g κ : ℝ) :
    Prop where
  space : ∀ t ∈ Icc a b, ∀ (e e' : Bool) (y z : ℤ), |(y:ℝ) - x₀| ≤ ρ → |(z:ℝ) - x₀| ≤ ρ →
    layerBest d n w e t y ≤ layerBest d n w e' t z + |(y:ℝ) - z| + h
  time : ∀ s t : Time, a ≤ s → s ≤ t → t ≤ b → ∀ (e e' : Bool) (y : ℤ), |(y:ℝ) - x₀| ≤ ρ →
    |layerBest d n w e t y - layerBest d n w e' s y| ≤ C * ((t:ℝ) - s + h)
  joined : ∀ (e : Bool) (s t : Time), a ≤ s → t ≤ b → before e s t → κ ≤ (t:ℝ) - s →
    ∀ y z : ℤ, |(y:ℝ) - x₀| ≤ W → |(z:ℝ) - x₀| ≤ W →
      ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w s e t y c z q ∧ g * ((t:ℝ) - s) - κ ≤ q

/-- The good new clocks: a path from x₀ back to x₀ through the whole slab beats the speed by β,
no piece beats it by H, and no two pieces without a common point beat it by G each. -/
structure GoodChange (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (x₀ : ℤ) (W g β H G : ℝ) :
    Prop where
  back : ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w a true b x₀ c x₀ q ∧
    g * ((b:ℝ) - a) + β ≤ q
  one : ∀ s e t x c y q, ¬ HighPiece d n w a b x₀ W g H s e t x c y q
  two : ∀ s e t x c y q s' e' t' x' c' y' q', HighPiece d n w a b x₀ W g G s e t x c y q →
    HighPiece d n w a b x₀ W g G s' e' t' x' c' y' q' →
      ∃ v z, Visits d n w s e t x c y q v z ∧ Visits d n w s' e' t' x' c' y' q' v z

/-- The old continuation. From both sites next to the change of colour at the cut r a path comes
to the site k at the age r₀ with loss at most lam. A best path from k is at x₀ at the top of the
slab. In the slab it moves by at most μ and beats the speed by at most μ. -/
structure OldPath (d : ℝ) (n : Counts) (w : Noise) (a b r₀ r : Time) (x₀ k : ℤ) (g lam μ : ℝ) :
    Prop where
  both : ∀ i : ℤ, i = k ∨ i = k + 1 → ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w r₀ true r i c k q ∧
    pathRest d n w r i ≤ q + pathRest d n w r₀ k + lam
  best : ∃ (c c' : List ℤ) (j : ℤ) (q q' : ℝ), NoiseRoute d n w b true r₀ k c x₀ q ∧
    NoiseRoute d n w a true b x₀ c' j q' ∧ pathRest d n w r₀ k ≤ q + q' + pathRest d n w a j ∧
      |(j:ℝ) - x₀| ≤ μ ∧ q' ≤ g * ((b:ℝ) - a) + μ

/-- What a changed path can lose when its piece in the slab is replaced by an old one. -/
def slabLoss (W h C g κ : ℝ) : ℝ := (C + g + 1) * κ + C * h + 2*W + 2*h + 1

/-- **The deterministic step.** Let M be the old best total and M' the new one. After the change
M' is at least M + θ + 1, both sites next to the change of colour at the cut r still have a path
to the level M + θ + 1, and at no cut u below the slab do both such sites have a path to the level
M + θ. The number θ is anything above the exclusion level G and the loss, and below the gain β less
what is lost on the way. The constants do not depend on the fraction. -/
def SlabStep : Prop :=
  ∀ (d : ℝ), 0 ≤ d → d ≤ 1 → ∀ (n n' : Counts) (w w' : Noise), good n → good n' →
    (∀ i, IsCadlag (w i)) → (∀ i, IsCadlag (w' i)) →
    ∀ (a b r₀ r T : Time), a ≤ b → b ≤ r₀ → r₀ ≤ r → r ≤ T →
    ∀ (x₀ : ℤ) (ρ W h C g κ β H G lam μ h₀ θ : ℝ),
      0 ≤ W → W + 1 ≤ ρ → μ ≤ ρ → 0 ≤ h → 0 ≤ C → 0 ≤ g → 0 ≤ κ →
      G + slabLoss W h C g κ < θ → θ + 1 + h₀ + lam + 2*μ + h ≤ β →
      SameOutside a b x₀ W n n' w w' → GoodSlab d n w a b x₀ ρ W h C g κ →
      GoodChange d n' w' a b x₀ W g β H G →
      ∀ (m : ℕ) (p : ℝ), OldPath d n w a b r₀ r x₀ (pathCut d n w T r m p) g lam μ →
        PathContact d n w T r m p h₀ →
        pathTop d n w T m p + θ + 1 ≤ pathTop d n' w' T m p ∧
        pathTop d n' w' T m p ≤ pathTop d n w T m p + H + slabLoss W h C g κ ∧
        PathContact d n' w' T r m p (pathTop d n' w' T m p - (pathTop d n w T m p + θ) - 1) ∧
        ∀ u ≤ a, ¬ PathContact d n' w' T u m p
          (pathTop d n' w' T m p - (pathTop d n w T m p + θ))

end TetrominoDeposition.Mix
