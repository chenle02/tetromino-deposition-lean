/-
Le Chen. A uniform starting level for every short time band. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.ScalePoint
public import TetrominoDeposition.Shells.Selected.RallyScales
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (Costs exitError exit_tail exit_error_pos)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

lemma start_tail (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (h : S.Physical v) (hcost : Costs P f S v) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ b : ℝ, 0 < b → b ≤ r/2 →
      ∀ u y : ℝ, ∀ E, Reads (fun X => ∃ p, Success (v 0) u (u+b) (S.W r) (C*S.B r) y X p) E →
        μ.real E ≤ ε := by
  obtain ⟨B₀,_,hc⟩ := hcost
  obtain ⟨F,C,k,hF,hC,hk,hl⟩ := hc (1/8) (by constructor <;> norm_num)
  obtain ⟨w,hw,hwe⟩ := exit_tail hC he
  have hE : 0 < exitError S 2 C w k := exit_error_pos h (by norm_num) hw hC
  refine ⟨exitError S 2 C w k + 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop S.t₀,Selected.Rally.grows h] with r hr hB b _ hb u y E hread
  have hW : 1 ≤ S.W r := one_le_pow₀ hB
  rw [measureReal_def,← hf.measure_preimage hread.1.nullMeasurableSet]
  refine le_trans ?_ ((hl r hr u ⌊y⌋ w hw).trans hwe)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg] with ω hω hmem hgood
  obtain ⟨p,hp⟩ := (hread.2 _ hω).mp hmem
  exact scale_no_success h hF hC hk hw hr hB hW hb hgood hp

end TetrominoDeposition.Shells.Common
