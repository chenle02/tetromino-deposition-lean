/-
Le Chen. Select the common launch test before the deterministic family. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.SourceAt
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

open Variables (Scales)

lemma source_draw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    {S : Scales} {v : ℝ → ℝ} {C ξ : ℝ}
    (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hs : S.Physical v) (hshare : Common.Shared P f μ S (v 0))
    (hC : 10 ≤ C) (hξ : 0 < ξ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop, 0 < r ∧ 2 ≤ S.W r ∧
      ∀ z, Nonempty (Draw P f μ (v 0) r (S.B r) (S.W r) C ξ K z) := by
  obtain ⟨read,k,_,hu⟩ := hshare
  obtain ⟨K,hK,he⟩ := hu (100*C) ξ (by linarith) hξ
  refine ⟨K,hK,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,
    Interior.sep_width hs (show (0:ℝ) < 2⁻¹ by norm_num)] with r he' hr hw
  have hW : 2 ≤ S.W r := by linarith only [hw]
  obtain ⟨b,L,_,hb,hL,hz⟩ := he'
  refine ⟨hr,hW,fun z => ?_⟩
  obtain ⟨h,hh,hl,hd⟩ := hz z.1 z.2
  exact source_at ho hc (hs.pos r hr) hW hC hK hb hL hh hl hd

end TetrominoDeposition.Shells.Count
