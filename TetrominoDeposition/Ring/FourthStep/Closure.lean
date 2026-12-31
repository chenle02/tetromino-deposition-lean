/-
Le Chen. A fourth-moment bound for successive real differences. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourthStep.Target
public import TetrominoDeposition.Ring.ColourMoment.Scalar

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

namespace FourthStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- One step, for any measure: membership by `MemLp.add`, the bound by the
scalar inequality of 5B (only the cubic mixed moment vanishes). -/
lemma pair {S Y : Ω → ℝ} (hS : MemLp S 4 P) (hY : MemLp Y 4 P)
    (hz : (∫ ω, (S ω)^3 * Y ω ∂P) = 0) :
    MemLp (S + Y) 4 P ∧ lpNorm (S + Y) 4 P ^ 2 ≤ lpNorm S 4 P ^ 2 + 4 * lpNorm Y 4 P ^ 2 :=
  ⟨hS.add hY, ColourMoment.scalar hS hY hz⟩

/-- The prefix iteration, by induction on n; only the first n terms are used. -/
lemma prefix_sum (Y : ℕ → Ω → ℝ) (n : ℕ)
    (hm : ∀ i < n, MemLp (Y i) 4 P)
    (hz : ∀ i < n, (∫ ω, ((∑ j ∈ Finset.range i, Y j) ω)^3 * Y i ω ∂P) = 0) :
    MemLp (∑ j ∈ Finset.range n, Y j) 4 P ∧
      lpNorm (∑ j ∈ Finset.range n, Y j) 4 P ^ 2 ≤
        4 * ∑ i ∈ Finset.range n, lpNorm (Y i) 4 P ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact ⟨MemLp.zero, by simp⟩
  | succ n ih =>
    obtain ⟨m,b⟩ := ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    obtain ⟨m',b'⟩ := pair m (hm n (Nat.lt_succ_self n)) (hz n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    exact ⟨m',b'.trans (by linarith)⟩

end FourthStep

theorem fourthStep.{u} : FourthStep.{u} := by
  intro Ω _ P _
  refine ⟨fun S Y hS hY hz => FourthStep.pair hS hY hz,?_⟩
  intro n Y S hm hz
  exact FourthStep.prefix_sum Y n hm hz

end TetrominoDeposition.Ring
