/-
Le Chen. Fixing the exterior (row 4, unit 4D): good exteriors for the two arcs, with the
exterior bounds that the crossing (4E) assumes. Book, Chapter 17 (proof of L:rc-gain).
-/
module

public import TetrominoDeposition.Ring.FourSites.Target
public import TetrominoDeposition.Ring.Crossing.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift FourCover Crossing

namespace Exterior

open scoped Classical in
/-- The letters of a word on C_{2L} at sites outside both arcs. -/
def part (L : ℕ) (u : List (Letter (2*L))) : List (Letter (2*L)) :=
  u.filter fun a => decide (((a.1.val : ℕ) : ℤ) ∈ exterior L)

open scoped Classical in
/-- The clocks of e at lines outside both arcs and those of x inside them.
The ring reads lines 0,…,L−1, where the arcs are the residues near 0. -/
def merge (L : ℕ) (e x : Cell.ClockField) : Cell.ClockField :=
  fun p => if p.1 ∈ exterior L then e p else x p

/-- The two exterior hypotheses of the 4E statement for the family w on [0,r], with rate 1/(4B),
allowance E and return cost F. -/
def Bounds (L : ℕ) (B E F v : ℝ) (r : Time) (w : Time → List (Letter (2*L))) : Prop :=
  (∀ a b : Time, a ≤ b → b ≤ r → ∀ i j : ℕ, i ≤ j →
    Returns.cut w a i → Returns.cut w b j →
    ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ exterior L → traceRing (piece w b i j) x y q V →
      Box.bound v (1 / (4 * B)) E a b x y q) ∧
  ∀ z ∈ marked L, Returns.onWord 0 r z (exterior L) v F w

end Exterior

open Exterior

/-- 4D · Exterior. Under the line inputs of 4B, impose L:rc-four on m
successive windows of duration h ≥ S under duplication, with the four
marked lifts. With W = B(h)², L ≥ C₀W, r = mh and p_G = exp(−C₀mL/W),
one measurable event G reads only the counts in (0,r] and has probability
at least p_G. The exteriors whose conditional duplicated probability of G
is at least p_G/2 have mass at least p_G/2; the interior clocks are
resampled through `merge`. On G, every full path has the shortfall δmB,
and every chronological family on [0,r] with the same exterior letters
satisfies the two 4E bounds with E = MmB and F = K₀mB. The constants do
not depend on h, L, m or the model. -/
def ExteriorBound.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ Cj pj : ℝ, 0 < Cj → 0 < pj →
    ∃ M K₀ C₀ S : ℝ, 0 ≤ M ∧ 1 ≤ K₀ ∧ 1 ≤ C₀ ∧ t₀ ≤ S ∧ t₁ ≤ S ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ A c → Box.lineShortfall P N K v B δ t₁ p →
        Box.fullJoin P N K v B 1 Cj pj →
        let X := fun ω => Cell.fieldOf (N ω) (K ω)
        ∀ h : Time, S ≤ (h : ℝ) →
          let b := B (h : ℝ)
          ∀ (L : ℕ) [NeZero L], C₀ * b^2 ≤ (L : ℝ) → ∀ m : ℕ, 1 ≤ m →
            let r : Time := (m : Time) * h
            let pG := Real.exp (-(C₀ * m * L / b^2))
            ∃ G : Set Cell.ClockField,
              (∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
                G = {Y | ringData L univ 0 r Y ∈ E}) ∧
              MeasurableSet G ∧
              pG ≤ P.real {ω | X ω ∈ G} ∧
              pG / 2 ≤ P.real {ω' | pG / 2 ≤ P.real {ω | merge L (X ω') (X ω) ∈ G}} ∧
              MeasurableSet {ω' | pG / 2 ≤ P.real {ω | merge L (X ω') (X ω) ∈ G}} ∧
              ∀ (n : Counts) (k : Cell.Bits), regular n → Cell.fieldOf n k ∈ G →
                let d := fun T : Time => doubled (word L n k T)
                fullPaths d 0 r (v * (r : ℝ) - δ * m * b) ∧
                ∀ w : Time → List (Letter (2*L)), Chronological r w →
                  (∀ T : Time, T ≤ r → part L (w T) = part L (d T)) →
                  Bounds L b (M * m * b) (K₀ * m * b) v r w

end TetrominoDeposition.Ring
