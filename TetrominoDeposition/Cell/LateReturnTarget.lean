/-
Le Chen. Returning a successful replacement to the original clock law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateChangeTarget
public import TetrominoDeposition.Cell.IncrementLine

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateReturn

/-- Remaining scores from the new field through physical time s
in box [−q,q+1]. -/
def reward (x : ClockField) (s : Time) (q : ℕ) : Profile ℝ :=
  ((fieldWord (-q : ℤ) (2*q+2) s x).map (restore (-q : ℤ) (2*q+2))).foldr readRow (fun _ => 0)

/-- The new field retains the old prefix. In large boxes the new
maximum is strictly higher, with a bounded increase. Outside the
change radius the reachable sites retain their old remaining scores. -/
def Improved (n : Counts) (b : Bits) (x : ClockField) (t s : Time)
    (y a i : ℤ) (d : ℕ) (h B : ℝ) : Prop :=
  let Z := joint n (marks b) t s y a
  let m := best n (marks b) t y a
  prefixAt s x = prefixAt s (fieldOf n b) ∧
    ∀ᶠ q : ℕ in atTop, (∃ m' : ℝ, evaluates Z (reward x s q) m' ∧
      m < m' ∧ m' ≤ m + (B-1)*h) ∧
      ∀ j : ℤ, Z j ≠ ⊥ → (d:ℤ) ≤ |i-j| → reward x s q j = rest n (marks b) s j

/-- One replacement per deterministic choice, with a fresh independent
copy. It has the original law before any restriction to successful draws. -/
def Replacement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ)
    (d : ℕ) (h η A B : ℝ) (S : Set Ω) : Prop :=
  ∃ (X : Ω × Ω → ClockField) (T : Set (Ω × Ω)), Measurable X ∧
    (μ.prod μ).map X = μ.map (fun w => fieldOf (N w) (M w)) ∧ MeasurableSet T ∧
    ∀ᵐ w ∂μ, w ∈ S →
      1 ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) * μ {v | (w,v) ∈ T} ∧
      ∀ᵐ v ∂μ, (w,v) ∈ T → Improved (N w) (M w) (X (w,v)) t s y a i d h B

end LateReturn

/-- Tests and successful choices at one time and price. -/
def LateSiteReturn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a : ℤ)
    (h η ω c₀ K c A B : ℝ) : Prop :=
  let d := FixedCount.budget A h
  let far := fun i => {w | (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a|}
  ∀ i : ℤ, ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ)
    (G F : ℕ → Set ClockField) (S : Fin d → Set Ω),
    TestList μ N M s i ω c₀ K c h lev u z G F ∧
    (∀ q, NullMeasurableSet (S q) μ) ∧
    (far i ∩ counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∉ failed s G F} =ᵐ[μ] ⋃ q, S q) ∧
    ∀ q, LateReturn.Replacement μ N M t s y a i d h η A B (S q)

/-- The slab construction up to the comparison of scores. -/
def LateReplacement (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ω : ℝ, 0 < ω → ω < η/10 →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∃ c₀ K c A₀ : ℝ,
      0 < c₀ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ B H : ℝ,
      1 ≤ B ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, H ≤ h →
          ∀ s : Time, 3 * h^P < (s:ℝ) → s ≤ t → ∀ a : ℤ,
            LateSiteReturn μ N M t s n a h η ω c₀ K c A B

/-- Derive the common winner and the returned contact and probability estimates. -/
def LateReturnSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LateReplacement.{u} α → LateChange.{u} α

end TetrominoDeposition.Cell
