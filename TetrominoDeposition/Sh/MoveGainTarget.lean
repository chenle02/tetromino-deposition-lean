/-
Le Chen. Parts L4 and L5, statement only. Reassignment of the clocks with a move
reward, and the gain in the price of two square anchors when their distance grows by one.
Book, Chapter 20, on the cut of Sh.MoveSearch. The one-cell case is Cell.Reassignment,
Cell.PairedWords and Cell.PriceGain. As credited in Chapter 13, the idea of competing sources came
from the Hexagon preprint on planar first-passage percolation contributed by Scott Armstrong.
-/
module
public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Sh.MoveSearchTarget
public import TetrominoDeposition.Cell.PriceGainTarget
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh

open Graphical Cell
open Cell.Competition (Pair Race Launch Letter Label labelLaw assign boxAssign decode locateLabel
  supplied raw keepOrdinary runPair Dominates)

universe u

namespace MoveSearch

variable (ρ : ℝ) (d : ℤ) (L : ℕ)

/-- An extra ring is clipped to the box of sites d, …, d+L−1. An
ordinary ring follows the rule on the line. -/
def boxSend (p : Race) (z : Launch) : Race :=
  match z.1 with
  | none => ⟨p.original, act ρ p.enlarged (boxAssign d L p.cut none) z.2, p.cut⟩
  | some _ => send ρ p z

/-- The letters of the enlarged system in increasing backward age.
Each site is chosen with the cut before the ring. -/
def moved : Race → List Launch → List Letter
  | _, [] => []
  | p, z::zs => (boxAssign d L p.cut z.1, z.2) :: moved (boxSend ρ d L p z) zs

def lineWord : Race → List Launch → List Letter
  | _, [] => []
  | p, z::zs => (assign p.cut z.1, z.2) :: lineWord (send ρ p z) zs

/-- The vacancy on the line is in the box before every ring. -/
def inside (p : Race) (w : List Launch) : Prop :=
  ∀ a z b, w = a ++ (z :: b) →
    let j := (a.foldl (send ρ) p).cut + 1
    d ≤ j ∧ j < d + L

def applyPair (Y : Pair) (w : List Letter) : Pair :=
  w.foldl (fun P z => act ρ P z.1 z.2) Y

/-- The larger of the two outputs 0 and y from the line of slope v,
the second one less vy and with the price b. -/
def priced (y : ℤ) (v b : ℝ) (w : List Letter) : ℝ :=
  let H := w.foldr (readRow ρ) (fun j => v * (j : ℝ))
  max (H 0) (H y - v * y + b)

def gain (y : ℤ) (v b : ℝ) (w : List Launch) : ℝ :=
  priced ρ (y+1) v b (moved ρ d L (runPair y v b) w) - priced ρ y v b (keepOrdinary w)

/-- The q-th box has the ordinary sites −q, …, q. The clock at q+1
supplies the extra rings. -/
def boxGain (y : ℤ) (v b : ℝ) (t : Time) (q : ℕ) (n : Counts) (B : Bits) : ℝ :=
  gain ρ (-q : ℤ) (2*q+2) y v b (supplied (-q : ℤ) (2*q+2) n B t)

end MoveSearch

open MoveSearch

/-- One permutation of the words of each length preserves the product
law. While the vacancy is in the box it is the assignment on the line. -/
def MoveReassignment : Prop :=
  ∀ (ρ : ℝ) (L : ℕ) [NeZero L] (d : ℤ),
    (∀ p w, inside ρ d L p w → moved ρ d L p w = lineWord ρ p w) ∧
    ∀ (p : Race) (m : ℕ), ∃ σ : Equiv.Perm (Fin m → Label L),
      (∀ x : Fin m → Label L,
        (List.ofFn (σ x)).map (locateLabel d) =
          moved ρ d L p ((List.ofFn x).map (decode d)) ∧
        ∀ i, (σ x i).2 = (x i).2) ∧
      ∀ α : unitInterval, MeasurePreserving σ (Measure.pi fun _ : Fin m => labelLaw L α)
        (Measure.pi fun _ : Fin m => labelLaw L α)

/-- The whole reassigned word, with its random length, has the law of
the original word in the enlarged box. -/
def MovePairedWords : Prop :=
  ∀ (ρ : ℝ) (d : ℤ) (L : ℕ) [NeZero L] (t : Time) (α : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (p : Race) (F : List Letter → ℝ),
      IdentDistrib (fun ω => F (moved ρ d L p (supplied d L (N ω) (B ω) t)))
        (fun ω => F (raw d L (N ω) (B ω) t)) P P

/-- On every finite word the two systems are searches of their own
letters, and enlarging the distance by one never lowers the maximum. -/
def MoveGain : Prop :=
  ∀ (ρ : ℝ) (y : ℤ), 1 ≤ y → ∀ (v b : ℝ) (d : ℤ) (L : ℕ) [NeZero L] (w : List Launch),
    let p := runPair y v b
    let r := w.foldl (boxSend ρ d L) p
    r.original = applyPair ρ p.original (keepOrdinary w) ∧
    r.enlarged = applyPair ρ p.enlarged (moved ρ d L p w) ∧
    Dominates r ∧ 0 ≤ gain ρ d L y v b w

section Hinge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- X − Y_n at slope v. Both scores are measured from the initial line. -/
def tiltedDiff (N : Ω → Counts) (t : Time) (v : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  anchorScore N t v 0 ω - anchorScore N t v n ω

/-- U_n(b) = E(X − Y_n − b)₊. -/
def tiltedHinge (P : Measure Ω) (N : Ω → Counts) (t : Time) (v : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ ω, max (tiltedDiff N t v n ω - b) 0 ∂P

end Hinge

/-- The price of two anchors at every real slope and price. The box
gains are nonnegative and their means tend to U_{n+1}(b) − U_n(b). -/
def AnchorHinge : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (t : Time) (v : ℝ),
    let U := tiltedHinge P N t v
    (∀ n : ℕ, Integrable (tiltedDiff N t v n) P ∧ (∫ ω, tiltedDiff N t v n ω ∂P) = 0 ∧
      anchorSpread P N t v n = 2 * U n 0) ∧
    (∀ (b : ℝ) (n : ℕ), 1 ≤ n →
      let D := fun q ω => boxGain 1 n v b t q (N ω) full
      (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
      Tendsto (fun q => ∫ ω, D q ω ∂P) atTop (𝓝 (U (n+1) b - U n b))) ∧
    (∀ b : ℝ, Monotone fun n => U n b) ∧ Monotone (anchorSpread P N t v)

/-- **L4 and L5 of the first inequality in E1.** -/
def AnchorReassign : Prop :=
  MoveReassignment ∧ MovePairedWords.{u} ∧ MoveGain ∧ AnchorHinge.{u}

end TetrominoDeposition.Sh
