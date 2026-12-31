/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PartitionRangesTarget
public import TetrominoDeposition.Cell.RestartTarget
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Use the first record through t, then start the second one at time zero.
Arrival numbers for marks start at zero at each site in each record. -/
def prependRecord (t : Time) (x y : Counts × Marks) : Counts × Marks :=
  (fun i r => x.1 i (min r t) + y.1 i (r-t),
   fun p => if p.2 < x.1 p.1 t then x.2 p else y.2 (p.1,p.2-x.1 p.1 t))

def clipRecord (t s : Time) (x : Counts × Marks) : Counts × Marks :=
  let y := resumeAt t x
  stopped y.1 y.2 s

/-- A point at i moves to i+k on (t,t+s]. All later points stay put. -/
def slideRecord (t s : Time) (k : ℤ) (x : Counts × Marks) : Counts × Marks :=
  let y := resumeAt t x
  prependRecord t x
    (prependRecord s (shift (-k) y.1,shiftMarks (-k) y.2) (resumeAt (t+s) x))

def recordScore (T : Time) (u : ℝ) (x : Counts × Marks) : ℝ :=
  lineScore x.1 x.2 0 (initialWindow T) .output u

end Chord

open Chord

/-- Conditional on the endpoint margin and usable envelope. Any coupling
on one regular piece. For translation the comparison variable lives on
a product extension. All probability bounds are for deterministic tests. -/
def ResampleAndTranslate.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable P N M h a q →
            ∀ u r : ℝ, Relevant h v a u T r →
              let S := fun t => heightScale h v a u t r
              let W := fun t => widthScale h v a u t r
              let π := r^(-q)
              let D := fun ω => (N ω,marks (M ω))
              let F := recordScore T u ∘ D
              (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
                let t := (i:Time)*s
                ∀ (N' : Ω → Counts) (M' : Ω → Bits), MarkedClocks α P N' M' →
                  let D' := fun ω => (N' ω,marks (M' ω))
                  (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
                    clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) →
                  P.real {ω | C*A*S s < |F ω-recordScore T u (D' ω)|} ≤
                    R^(-(11000:ℝ))*π) ∧
              ∀ t s b d : Time, t+s ≤ T → (T:ℝ)/R ≤ (b:ℝ) →
                (b:ℝ)*A^2000 ≤ (T:ℝ) → (d:ℝ) = (b:ℝ)*A^800 →
                ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W b⌉₊:ℝ) →
                  let G := recordScore T u ∘ slideRecord t s k ∘ D
                  let Q := P.prod (P.prod P)
                  IdentDistrib G F P P ∧
                    ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
                      Q.real {ω | F' ω+C*A*S d < max (F ω.1) (G ω.1)} ≤
                        R^(-(10500:ℝ))*π

end TetrominoDeposition.Cell
