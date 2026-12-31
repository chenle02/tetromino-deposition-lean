/-
Le Chen. A shortfall with returns at four sites on the duplicated ring, L:rc-four. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift FourCover

/-- L:rc-four, conditional on the line inputs of L:rc-box, L:tt-shortfall
and L:rc-join at D = 1. On C_{2L} with duplicated clocks fix four lifts.
One measurable event reads only the counts in (s,t]. It has probability
at least exp(−C₀L/W), W = B², and on it, for every regular record:
1. every full path has raw reward at most v(t−s) − δB, with the δ of the
   line input;
2. every path between two ordered cuts obeys the penalty |x−y|/(4B)
   with allowance MB;
3. at each of the four lifts there is a return on every subinterval,
   between any two ordered cuts, staying within distance W, with raw
   reward at least v(b−a) − K₀B.
Cuts may lie between the two copies of a duplicated launch. The constants
do not depend on the sites, the window or the width L. -/
def FourSitesBound.{u} : Prop :=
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
        ∀ s t : Time, s ≤ t → S ≤ (t : ℝ) - s →
          let b := B ((t : ℝ) - s)
          ∀ (L : ℕ) [NeZero L], C₀ * b^2 ≤ (L : ℝ) → ∀ x : Fin 4 → ℤ,
            ∃ G : Set Cell.ClockField,
              (∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
                G = {Y | ringData L univ s t Y ∈ E}) ∧
              MeasurableSet G ∧
              Real.exp (-(C₀ * L / b^2)) ≤ P.real {ω | X ω ∈ G} ∧
              ∀ (n : Counts) (m : Cell.Bits), regular n → Cell.fieldOf n m ∈ G →
                let w := fun T : Time => doubled (word L n m T)
                fullPaths w s t (v * ((t : ℝ) - s) - δ * b) ∧
                allCuts w s t (fun a₁ a₂ x y q => Box.bound v (1/(4*b)) (M*b) a₁ a₂ x y q) ∧
                ∀ i : Fin 4, Returns.onWord s t (x i)
                  {y : ℤ | |(y : ℝ) - x i| ≤ b^2} v (K₀ * b) w

end TetrominoDeposition.Ring
