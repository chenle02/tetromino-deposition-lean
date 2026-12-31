/-
Le Chen. Transfer fixed-count variances from one test space to every IID stream. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Experiment
public import TetrominoDeposition.Ring.FixedVariances.Rows
public import TetrominoDeposition.Ring.LawTransfer.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical FixedVariances

attribute [local instance] Lift.wordSpace Lift.wordSingleton

theorem fixedVariances.{u} : FixedVariances.{u} := by
  intro α B c C hc hC
  obtain ⟨ε,k,K,hε,hk,hK,h⟩ := uniform.{u} α hc hC
  refine ⟨ε,k,K,hε,hk,hK,?_⟩
  intro L _ hL l T hT ha he n t W ht hb early late Ω _ P _ w hw tab S _ Q _ Z hz H V U
  obtain ⟨R, mR, μ, pμ, Y, J, hy, mj, hi, hj⟩ := experiment.{u} hL α n
  obtain ⟨same,_,_,transfer⟩ := lawTransfer.{u} L α
  have hj' : HasLaw J (poissonMeasure (L*t.toNNReal)) μ := by
    rw [show L * t.toNNReal = (n : ℝ≥0) from parameter n]
    exact hj
  have read := transfer Ω P w t.toNNReal B T c C hw
  rw [Real.coe_toNNReal t (zero_le_one.trans ht)] at read
  have test := on_test h hL hy mj hi hj hT ha he ht hb early late
    (read tab R μ Y hy J mj hi hj')
  have hd := same R S μ Q Y Z hy hz n
  have ev : variance (fun ω => height (Y ω) n 0) μ = V :=
    (hd.comp (measurable_pi_apply 0)).variance_eq
  have eu : variance (fun ω => mean (height (Y ω) n)) μ = U :=
    (hd.comp measurable_mean).variance_eq
  have hl : 3 ≤ L := by omega
  refine ⟨statistics_fixed (wordDynamics hl) (cell_admissible hl α) hz n,?_⟩
  rw [← ev, ← eu]
  exact test

end TetrominoDeposition.Ring
