/-
Le Chen. A common tolerance for the two readouts and both rows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Absorb
public import TetrominoDeposition.Ring.ScalarCount.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.FixedVariances

open Graphical Crossover

def Comparison.{u} (α : unitInterval) (c C ε k K : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 6 ≤ L →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (Z : S → Stream L), IID P (letterLaw L (Cell.cellLaw α)) Z →
    ∀ (n : ℕ) (J : S → ℕ), Measurable J → IndepFun J Z P → HasLaw J (poissonMeasure n) P →
    ∀ F : Surface L → ℝ, (F = mean ∨ ∃ x : ZMod L, F = fun h => h x) →
      let X := fun ω => F (height (Z ω) (J ω))
      let Y := fun ω => F (height (Z ω) n)
      let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
      ∀ d : ℝ, 0 < d → Real.sqrt (((n:ℝ)/L)/L) ≤ ε*d →
        bounds c C (variance X P) (d^2) → MemLp X₀ 4 P → lpNorm X₀ 4 P ≤ C*d →
        bounds k K (variance Y P) (d^2)

lemma uniform.{u} (α : unitInterval) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ ε k K : ℝ, 0 < ε ∧ 0 < k ∧ k ≤ K ∧ Comparison.{u} α c C ε k K := by
  obtain ⟨A,hA,compare⟩ := scalarCount.{u}
  obtain ⟨ε,k,K,hε,hk,hK,step⟩ := absorb hA hc hC
  refine ⟨ε,k,K,hε,hk,hK,?_⟩
  intro L _ hL S _ P _ Z hz n J mj hi hj F hf X Y X₀ d hd hr hv hf₀ hb
  obtain ⟨_,_,_,_,_,_,up,sd,low⟩ :=
    compare α L (by omega) S P Z hz F hf n J mj hj hi
  exact step d _ _ _ hd hr hv up
    ((low d c C hd hc (hc.trans_le hC) hv.1 ⟨hf₀,hb⟩).trans sd) (variance_nonneg _ _)

end TetrominoDeposition.Ring.FixedVariances
