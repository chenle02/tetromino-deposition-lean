/-
Le Chen. Projection of the shortfall event with a free terminal site. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.Lift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

universe u

lemma projection {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    (hα : 0 < (α:ℝ)) (hm : MarkedClocks α P N M) (s : Time) (W E : ℝ) :
    let v := Cell.velocity P N (Cell.marks ∘ M) 0
    let I : Visit := (exitStarts 0 W,0,0)
    let h := v*(s:ℝ)-E
    let F := {ω | ¬ onLine s I h (N ω) (M ω)}
    NullMeasurableSet F P ∧
      ∀ (L : ℕ) [NeZero L], 6 ≤ L →
        let G := {ω | ¬ onRing L s I h (N ω) (M ω)}
        MeasurableSet G ∧ P.real F ≤ P.real G := by
  intro v I h F
  have lift (L : ℕ) [NeZero L] (hL : 3 ≤ L) :=
    (comparison.{u} α hα).2 Ω P N M hm L hL (exitStarts 0 W) s (-E) 0 0 le_rfl
  have raw : -E + Cell.velocity P N (Cell.marks ∘ M) 0 * (s:ℝ) = h := by
    rw [add_comm]
    rfl
  have hf := (lift 3 le_rfl).2.1
  rw [raw] at hf
  refine ⟨hf.compl,?_⟩
  intro L _ hL G
  obtain ⟨hg,_,_,_,hc⟩ := lift L (by omega)
  have hg' := hg 0
  rw [raw] at hc hg'
  simp only [pow_zero,one_mul] at hg'
  refine ⟨hg'.compl,?_⟩
  change P.real {ω | onLine s I h (N ω) (M ω)}ᶜ ≤
    P.real {ω | onRing L s I h (N ω) (M ω)}ᶜ
  rw [probReal_compl_eq_one_sub₀ hf,probReal_compl_eq_one_sub hg']
  exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top P _) hc) _

end TetrominoDeposition.Ring.Shortfall
