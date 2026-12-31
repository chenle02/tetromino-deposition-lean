/-
Le Chen. The cost of a local failure, at a fixed price, launch time and counted site, under
the original law. Statement only. Book, Chapter 15 (L:fixed-redraw).
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace Redraw

/-- The prefix at the physical time s: the increments of every clock after s. -/
def prefixAt (s : Time) (x : ClockField) : ClockField :=
  restart (fun _ => s) x

/-- The fields on which some active test fails. Entry k is active when the
prefix lies in G k, and it fails when the field lies in F k. -/
def failed (s : Time) (G F : ℕ → Set ClockField) : Set ClockField :=
  {x | ∃ k, prefixAt s x ∈ G k ∧ x ∈ F k}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Contact at allowance x with the site i counted at the same allowance. -/
def counted (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ) (x : ℝ) : Set Ω :=
  {w | Contact (N w) (marks (M w)) t s y a x ∧
    ((best (N w) (marks (M w)) t y a - x : ℝ) : WithBot ℝ) ≤
      total (N w) (marks (M w)) t s y a i}

/-- The prefix lies in the gate. -/
def gate (N : Ω → Counts) (M : Ω → Bits) (s : Time) (G : Set ClockField) : Set Ω :=
  {w | prefixAt s (fieldOf (N w) (M w)) ∈ G}

/-- A list of tests about the site i at the launch time s. Entry k has
the dyadic radius 2^(lev k), at least c₀ h, a fixed centre at the time s − u k
and the site i + z k, a test local in the box of that radius about the centre,
and a gate on the prefix. For each prefix at most K (1 + R)^K entries of radius
R are active. Each test fails with probability at most K exp(−c R^(1−om)). -/
def TestList (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (s : Time) (i : ℤ)
    (om c₀ K c h : ℝ) (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ)
    (G F : ℕ → Set ClockField) : Prop :=
  (∀ k, c₀ * h ≤ (2:ℝ)^(lev k) ∧ MeasurableSet (G k) ∧
    SpatialTest.IsLocal (SpatialTest.box (s - u k) (K * (2:ℝ)^(lev k)).toNNReal (i + z k)
      (K * (2:ℝ)^(lev k))) (F k) ∧
    μ {w | fieldOf (N w) (M w) ∈ F k} ≤
      ENNReal.ofReal (K * Real.exp (-(c * (2:ℝ)^((lev k : ℝ) * (1-om)))))) ∧
  ∀ (x : ClockField) (j : ℕ),
    {k | lev k = j ∧ x ∈ G k}.encard ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞)

end Redraw

open Redraw

/-- The cost of a failure, for one price, one launch time and one counted
site, restricted to any gate on the prefix. The site and the gate are the same
on both sides. -/
def RedrawCost (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∀ c₀ K c : ℝ, 0 < c₀ → 1 ≤ K → 0 < c →
    ∃ A D c' : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 1/c₀ ≤ D ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      ∀ t s : Time, 0 < s → s ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ (a i : ℤ) (h : ℝ), 1 ≤ h →
      ∀ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (G F : ℕ → Set ClockField),
        TestList μ N M s i om c₀ K c h lev u z G F →
        ∀ G₀ : Set ClockField, MeasurableSet G₀ →
          μ (gate N M s G₀ ∩ counted N M t s n a i h ∩
              {w | fieldOf (N w) (M w) ∈ failed s G F}) ≤
            ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
              ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
                μ (gate N M s G₀ ∩ counted N M t s n a i (D * 2^l)) else 0)

/-- The redraw uses the local cover for the remaining scores. -/
def RedrawFromCover : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LocalCover.{u} α → RedrawCost.{u} α

end TetrominoDeposition.Cell
