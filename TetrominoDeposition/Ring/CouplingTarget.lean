/-
Le Chen. Statement of the coupling of L and L+1 sites in the proof of T:ring-sign. Book,
Chapter 13, with Chapters 2 and 5. Statement only.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import TetrominoDeposition.Cell.WindowTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

/-- The transposed update. A score at a covered column a+j makes an offer at each
column a+c that the launch reads. Keep the largest of the old score and the offers. -/
def pullBack (η : ZMod L → ℤ) (a : Letter L) : ZMod L → ℤ := fun z =>
  ((footprint a.2 ×ˢ readers a.2).filter fun p => a.1 + p.2 = z).fold max (η z)
    fun p => η (a.1 + p.1) + weight a.2 p.1 p.2

/-- The scores after the letters w, first letter first, from the scores η. -/
def pullWord (η : ZMod L → ℤ) (w : List (Letter L)) : ZMod L → ℤ := w.foldl pullBack η

/-- On some interval of L integers the larger ring is ahead by at least b. -/
def AboveCut (η : ZMod L → ℤ) (ξ : ZMod (L+1) → ℤ) (b : ℤ) : Prop :=
  ∃ k : ℤ, ∀ x : ℤ, k - L < x → x ≤ k → η x + b ≤ ξ x

/-- The law of one tick for the smaller ring: a uniform slot among L+1 and,
independently, a letter of the ring of L sites. -/
def tickLaw (L : ℕ) [NeZero L] (μ : Measure Mark) : Measure (Fin (L+1) × Letter L) :=
  (uniformOn (univ : Set (Fin (L+1)))).prod (letterLaw L μ)

/-- The letters among the first n ticks that the smaller ring keeps. It drops the
letter when the slot is the last one. -/
def keptPrefix (w : ℕ → Fin (L+1) × Letter L) (n : ℕ) : List (Letter L) :=
  ((List.range n).filter fun i => (w i).1 ≠ Fin.last L).map fun i => (w i).2

/-- One space carries both rings, tick by tick, from any scores that are ordered on an
interval of L sites, zero scores for example. The larger ring takes a letter at every
tick and the smaller one with chance L/(L+1). At every tick there is an interval of L
sites on which the larger ring is ahead by the gain b. For the interacting mark g the
mean gain in n ticks is at least (p_g/(L+1))^m for each full block of m = 10L+1 ticks. -/
def RingCouplingTarget : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    ∀ g : Mark, μ {g} ≠ 0 → Cell.interacting g →
    ∀ (η : ZMod L → ℤ) (ξ : ZMod (L+1) → ℤ), AboveCut η ξ 0 →
      ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
        ∃ (Z : S → ℕ → Letter (L+1)) (W : S → ℕ → Fin (L+1) × Letter L) (b : S → ℕ → ℕ),
          IID P (letterLaw (L+1) μ) Z ∧ IID P (tickLaw L μ) W ∧ Measurable b ∧
          (∀ᵐ ω ∂P, ∀ n, AboveCut (pullWord η (keptPrefix (W ω) n))
            (pullWord ξ ((List.range n).map (Z ω))) (b ω n)) ∧
          ∀ n : ℕ, ((n / (10*L+1) : ℕ) : ℝ) * (μ.real {g} / ((L : ℝ)+1)) ^ (10*L+1) ≤
            ∫ ω, (b ω n : ℝ) ∂P

end TetrominoDeposition.Ring
