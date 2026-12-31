/-
Le Chen. Restricting the search for the height to a window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.ConfinedLaw.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

namespace Restriction

/-- Integer rewards of paths from the output lift x to any input lift.
Every visited lift, including both ends, stays within r of x. -/
def weights {L : ℕ} (w : List (Letter L)) (x : ℤ) (r : ℝ) : Set ℤ :=
  {k | ∃ y V, traceRing w x y k V ∧ ∀ z ∈ V, |(z:ℝ) - x| ≤ r}

/-- H_j(x) of the book from a flat start: the best reward within distance
j·W of x, W = b², and the full height as soon as j·W ≥ L/4. -/
def height {L : ℕ} [NeZero L] (w : List (Letter L)) (x : ℤ) (W : ℝ) (j : ℕ) : ℝ :=
  if (L:ℝ)/4 ≤ j * W then run w 0 (x : ZMod L) else ((sSup (weights w x (j * W)) : ℤ) : ℝ)

end Restriction

open Restriction

/-- E:rc-restrict conditional on the inputs of L:rc-return at D = 1, in the early range B(s)² ≤ L
with W = B(s)². For every N > 0 one constant K serves every width, window, site x and j ≥ 1.
The restricted height never exceeds the height. While the search is confined it is read, on
regular records, by one measurable function of the local data on its window, which is what the
colouring of L:rc-early uses. -/
def Restriction.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p : ℝ, 0 < C → 0 < p → ∀ N : ℝ, 0 < N →
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N' : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N' M →
        let v := Cell.velocity P N' (Cell.marks ∘ M) 0
        Box.fullPenalty P N' M v B t₀ A c → Box.fullJoin P N' M v B 1 C p →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ t u : Time, t ≤ u →
          let s := (u:ℝ) - t
          let b := B s
          t₀ ≤ s → b^2 ≤ (L:ℝ) → ∀ (x : ℤ) (j : ℕ), 1 ≤ j →
            let w := fun m r => (word L m r u).drop (total (sites L m) t)
            let H := fun ω => run (w (N' ω) (M ω)) 0 (x : ZMod L)
            let Hj := fun ω => Restriction.height (w (N' ω) (M ω)) x (b^2) j
            (∀ ω, Hj ω ≤ H ω) ∧ Measurable Hj ∧
            MemLp (fun ω => H ω - Hj ω) 4 P ∧
            lpNorm (fun ω => H ω - Hj ω) 4 P ≤ K * b * (j:ℝ)^(-N) ∧
            ((j:ℝ) * b^2 < (L:ℝ)/4 →
              ∃ φ : (Cell.Observation → ℕ) → ℤ, Measurable φ ∧
                ∀ m r, regular m →
                  sSup (weights (w m r) x (j * b^2)) =
                    φ (localData (Icc ⌈(x:ℝ) - j * b^2⌉ ⌊(x:ℝ) + j * b^2⌋) t u (rep L) m r))

end TetrominoDeposition.Ring
