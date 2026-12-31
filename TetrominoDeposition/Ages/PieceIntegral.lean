/-
Le Chen. Averaging the common start separately on each part of a trial. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PieceVariation
public import TetrominoDeposition.Ages.ReversalRead
public import TetrominoDeposition.Ages.PinnedInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

lemma piece_integral {E : Set Ω} (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GradientInput a H) (hu : |u| ≤ a) (hz : 0 ≤ z) (hT : 0 ≤ T) (hN : 1 ≤ N)
    (hy : Integrable (X.centerCharge u T z N) X.law)
    (he : X.Reads (X.future z) E) (hs : E ⊆ X.reversal z T u B N) :
    (∫ ω in E, X.centerCharge u T z N ω ∂X.law) ≤ 8*B*X.law.real E := by
  refine reversal_integral h hk hz hT hy he hs ?_
  intro i j hij F hF _ hi hj
  obtain ⟨hx,hx',_⟩ := pin_input h hk hg hu hz j hF
  have hi' : Integrable (fun ω => 2*X.pinScore u z j ω) (X.law.restrict F) :=
    (hx.const_mul 2).integrableOn
  refine le_trans (integral_mono_ae hy.integrableOn ((integrable_const (8*B)).sub hi') ?_) ?_
  · filter_upwards [ae_restrict_mem₀ (hF.nullSet (X.clock_cut h z).2.1),
      ae_restrict_of_ae hk.1] with ω hω hw
    exact piece_variation h hw.1 hw.2 hz hT hN hij (hi hω) (hj hω)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi',setIntegral_const,integral_const_mul,hx',mul_zero,
    sub_zero,smul_eq_mul,mul_comm]

end Diagram

end TetrominoDeposition.Ages
