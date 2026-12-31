/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget
public import TetrominoDeposition.Cell.RestartInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma interacting_atom (h : 0 < μ {g | interacting g}) :
    ∃ g, interacting g ∧ 0 < μ.real {g} := by
  by_contra! he
  let S := {g | interacting g}
  have hz (g : S) : μ {g.val} = 0 := by
    by_contra hne
    exact (he g.val g.property).not_gt
      (ENNReal.toReal_pos hne (measure_ne_top _ _))
  have e : S ⊆ ⋃ g : S, {g.val} := fun g hg => mem_iUnion.mpr ⟨⟨g,hg⟩,rfl⟩
  exact h.ne' (measure_mono_null e (measure_iUnion_null hz))

def trial (i : ℤ) (g : Mark) : Set Catalogue :=
  {r | r.1 i 1 = 1 ∧ r.2 (i,0) = g}

lemma trial_meas (i : ℤ) (g : Mark) : MeasurableSet (trial i g) := by
  have mn : Measurable (fun r : Catalogue => r.1 i 1) := measurable_fst.eval.eval
  have mb : Measurable (fun r : Catalogue => r.2 (i,0)) := measurable_snd.eval
  exact (mn (measurableSet_singleton 1)).inter (mb (measurableSet_singleton g))

lemma trial_stop (r : Catalogue) (i : ℤ) (g : Mark) :
    atCut 1 r ∈ trial i g ↔ r ∈ trial i g := by
  simp only [atCut,stopped,trial,mem_ofPred_eq,min_self]
  apply and_congr_right
  intro h
  simp [h]

def trialProb (μ : Measure Mark) (g : Mark) := Real.exp (-1) * μ.real {g}

end TetrominoDeposition.Cell
