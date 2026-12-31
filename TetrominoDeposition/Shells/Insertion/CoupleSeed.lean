/-
Le Chen. S6 insertion. Realize the second coordinate using a single uniform seed. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Target
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

open scoped ProbabilityTheory

lemma realize_pair {π : Measure (Code × Code)} [IsProbabilityMeasure π]
    {ν : Measure Code} (h₁ : π.map Prod.fst = ν) :
    ∃ s : Code → unitInterval → Code, Measurable (uncurry s) ∧
      (ν.prod volume).map (fun w : Code × unitInterval => (w.1,s w.1 w.2)) = π := by
  let κ := condDistrib Prod.snd Prod.fst π
  obtain ⟨s,hs,hk⟩ := κ.exists_measurable_map_eq_unitInterval
  have hπ : ν ⊗ₘ κ = π := by
    rw [← h₁]
    exact (compProd_map_condDistrib measurable_fst.aemeasurable
      measurable_snd.aemeasurable).trans Measure.map_id
  refine ⟨s,hs,Eq.trans ?_ hπ⟩
  have : IsProbabilityMeasure ν := h₁ ▸
    (Measure.isProbabilityMeasure_map_iff (μ := π) measurable_fst.aemeasurable).mpr inferInstance
  have hm : Measurable (fun w : Code × unitInterval => (w.1,s w.1 w.2)) :=
    measurable_fst.prodMk hs
  ext E hE
  rw [Measure.map_apply hm hE,Measure.prod_apply (hE.preimage hm),Measure.compProd_apply hE]
  refine lintegral_congr fun x => ?_
  rw [← hk x,Measure.map_apply (show Measurable (s x) from hs.comp measurable_prodMk_left)
    (hE.preimage measurable_prodMk_left)]
  rfl

def uniformKernel {s : Code → unitInterval → Code} (hs : Measurable (uncurry s)) :
    Kernel Code Code where
  toFun x := volume.map (s x)
  measurable' := by
    refine Measure.measurable_measure.mpr fun E hE => ?_
    have hm (x) : Measurable (s x) := hs.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hE]
    exact measurable_measure_prodMk_left (hE.preimage hs)

lemma uniform_markov {s : Code → unitInterval → Code} (hs : Measurable (uncurry s)) :
    IsMarkovKernel (uniformKernel hs) := by
  refine ⟨fun x => ?_⟩
  have hm : Measurable (s x) := hs.comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

end TetrominoDeposition.Shells.Insertion
