/-
Le Chen. Unit (iii) AffineTails lower tail: bridge to the built clock-field
`Reads`/`Sees` lemmas on `Ages.Diagram` instantiated with our exact model and
exact physical windows. For real scale `X.physical s = (s / α).toNNReal`, the
parameters `a' = α * a` and `p' = α * (t - a)` give `slab` equal to physical
window `(a, t]`, and `X.past (α * t)` / `X.future (α * t)` are the clock cut
records at physical cut `t`. This gives `Reads` measurability of `passage` and
`wScoreR` events and `IndepFun` of past/future clock records from `clock_cut`.
-/

module

public import TetrominoDeposition.Ages.ReadScore
public import TetrominoDeposition.Ages.ClockCut
public import TetrominoDeposition.Ages.KernelAssociation
public import TetrominoDeposition.Ages.KernelReader
public import TetrominoDeposition.Ages.KernelLaw
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Speed.AffineTails.ChainIndep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def ltDiagram (α : unitInterval) (hα : 0 < (α : ℝ)) {S : Type v} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (N : S → Counts) (B : S → Bits)
    (hM : MarkedClocks α P N B) : Diagram S :=
  { α := α, pos := hα, law := P, prob := inferInstance, N := N, B := B, clocks := hM }

lemma physical_sc [MeasurableSpace S] (X : Diagram S) (t : Time) :
    X.physical ((X.α : ℝ) * (t : ℝ)) = t := by
  unfold Diagram.physical
  rw [mul_div_cancel_left₀ _ (ne_of_gt X.pos)]
  exact Real.toNNReal_coe

lemma slab_eq_phys [MeasurableSpace S] (X : Diagram S) (hα : 0 < (X.α : ℝ))
    {a t : Time} (hat : a ≤ t) :
    X.slab ((X.α : ℝ) * (a : ℝ)) ((X.α : ℝ) * ((t : ℝ) - (a : ℝ))) =
      (⟨(a, t), hat⟩ : Window) := by
  have hatR : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
  have ha0 : (0 : ℝ) ≤ (X.α : ℝ) * (a : ℝ) := mul_nonneg hα.le (by positivity)
  have hp0 : (0 : ℝ) ≤ (X.α : ℝ) * ((t : ℝ) - (a : ℝ)) := mul_nonneg hα.le (sub_nonneg.mpr hatR)
  apply Subtype.ext
  apply Prod.ext
  · rw [Diagram.slab_start]
    exact physical_sc X a
  · rw [Diagram.slab_finish X ha0 hp0]
    have hsum : (X.α : ℝ) * (a : ℝ) + (X.α : ℝ) * ((t : ℝ) - (a : ℝ)) = (X.α : ℝ) * (t : ℝ) := by ring
    rw [hsum]
    exact physical_sc X t

lemma kernelInput_of_model [MeasurableSpace S] (X : Diagram S) (h : LineInput) :
    X.KernelInput := by
  refine ⟨X.kernel_search, ?_, ?_, ?_⟩
  · intro a _ p _ i
    exact X.kernel_shift_law a p i
  · intro p _
    obtain ⟨hm, hiff⟩ := X.kernel_reader h p
    exact ⟨fun f x y k => Diagram.reads (X.physical p) f x y k, hm, hiff⟩
  · intro p _ u v s t
    exact X.kernel_assoc h p u v s t

end AffineTails
end TetrominoDeposition.Speed
