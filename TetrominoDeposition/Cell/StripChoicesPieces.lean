/-
Le Chen. Interfaces at a fixed value of the scale parameter. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesChildren

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

/-- The body of Z06 at H, used only to instantiate its quantified estimate. -/
def DivisionAt (D₀ C₀ C H : ℝ) : Prop :=
  let A := base H
  let R := periodRatio H
  ∀ (j n W L K : ℕ) (T s l : Time),
    0 < T → 0 < j → 0 < n → (j:Time)*s = T → (n:Time)*l = s →
    (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R →
    A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
    ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
      MarkedClocks α ρ frames flags →
      ∀ (v : ℝ → ℝ) (r u ν : ℝ) (b : Bool) (m z q π S S₁ M w₀ w₁ : ℝ),
        let B := A^2*S₁
        let Y := recordScore T u ∘ tape
        let G := rampTail b m z q ∘ recordScore T u
        let X := G ∘ tape
        let t := fun i : ℕ => (i:Time)*s
        let a := fun i (k : ℕ) => t i + (k:Time)*l
        0 < z → 8 ≤ q → 0 < π → 0 < S → 0 < S₁ →
        B ≤ 2*S → (j:ℝ)*n*S₁^2 ≤ 4*S^2 → M < z/q →
        0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ < (K:ℝ)*W →
        rampMoment ρ X z q π D₀ S →
        sideMass ρ Y b m ((1-2/q)*z) ≤ D₀*π →
        sideMass ρ Y b m ((1-3/q)*z) ≤ D₀*π →
        (∀ i < j, childChanges ρ α T (t i) s u b m z q M R π D₀ S) →
        (∀ i < j, ∀ k < n, childChanges ρ α T (a i k) l u b m z q B R π D₀ S) →
        (∀ x ∈ shifts L,
          let Z := fun i => G ∘ slideRecord (t i) s (x*(W:ℤ)) ∘ tape
          (∑ i ∈ Finset.range j, ∫ f, (X f - Z i f)^2 ∂ρ) ≤
            D₀*A^(-(590:ℝ))*S^2*π) →
        (∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
          ∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v r u ν
            C₀ A R S₁ w₁ w₀ T l (j*n)) →
        childEnergy ρ tape G s l j n ≤ C*A^(-(10:ℝ))*π*S^2

/-- The range event uses the same left supporting slope for every partition. -/
def Ranges (ρ : Measure Film) (T : Time) (v : ℝ → ℝ) (a u C₀ A R π : ℝ)
    (S W : Time → ℝ) : Prop :=
  ∀ l : Time, (l:ℝ) ∈ Icc ((T:ℝ)/R) (2*T) → ∀ j : ℕ, 0 < j → (j:Time)*l = T →
    ∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
      ∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v a u (leftRate v u)
        C₀ A R (S l) (W l) (W T) T l j

lemma interval {H d : ℕ} (hd : d ≤ 100*H) (T : Time) :
    (length H T d:ℝ) ∈ Icc ((T:ℝ)/periodRatio H) (2*T) := by
  have h := length_range hd T
  have he : (length H T d:ℝ) ≤ T := by exact_mod_cast h.2
  exact ⟨h.1,he.trans (by linarith [T.coe_nonneg])⟩

lemma next_ratio {H d : ℕ} {T : Time} {S : Time → ℝ} (hd : d < 100*H)
    (hy : RampScales T (periodRatio H) S) :
    (count H d:ℝ)*arity H*(S (length H T (d+1)))^2 ≤ 4*(S T)^2 := by
  rw [← Nat.cast_mul,← grid]
  exact (ratios hy (show d+1 ≤ 100*H from hd) (length_range hd T).1).2.1

end StripChoices

end TetrominoDeposition.Cell
