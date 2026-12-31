/- Le Chen. V.1. Exponential comparison for consecutive flat winners. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.AnchorLegs
public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical (Time Counts Clocks)
open Anchor
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Use the counting partition from Q0 for the increasing exponential. -/
lemma high_mul (h : Clocks P N) (a b : Time) {θ : ℝ} (hθ : 0 ≤ θ) :
    mgf (anchorScore N a 0 0) P θ * mgf (anchorScore N b 0 0) P θ ≤
    mgf (anchorScore N (a+b) 0 0) P θ := by
  have hρ : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨X,Y,A,F,G,hX,hY,hi,hA,hF,hG,hc,hle,lF,lG⟩ := two_legs hρ h .output 0 0 a b
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ*x))
  have hφ : Measurable φ := (measurable_id.const_mul θ).exp.ennreal_ofReal
  have lift (t : Time) : ENNReal.ofReal (mgf (anchorScore N t 0 0) P θ) =
      ∫⁻ ω, φ (anchorScore N t 0 0 ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal
      ((anchorMoments.2 1 hρ Ω P N h (Cell.initialWindow t) 0 .output 0 θ hθ).1)
      (ae_of_all _ fun _ => Real.exp_nonneg _)
  obtain ⟨E,hE,hd,hu,hs⟩ := split_choice hX hY hi hA hc (K := φ ∘ F) (hφ.comp hF)
    (V := fun i => φ ∘ G i) (fun i => hφ.comp (hG i))
  have total (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂P = ∑' k, ∫⁻ ω in E k, f ω ∂P := by
    rw [← lintegral_iUnion hE hd,Measure.restrict_eq_self_of_ae_mem hu]
  apply (ENNReal.ofReal_le_ofReal_iff mgf_nonneg).mp
  rw [ENNReal.ofReal_mul mgf_nonneg,lift,lift,lift]
  have h₁ : ∫⁻ ω, φ (anchorScore N a 0 0 ω) ∂P = ∫⁻ ω, φ (F (X ω)) ∂P :=
    (lF.comp hφ).lintegral_eq.symm
  rw [h₁,total,← ENNReal.tsum_mul_right,total (fun ω => φ (anchorScore N (a+b) 0 0 ω))]
  refine tsum_le_tsum fun k => ?_
  obtain ⟨i,hi',eq⟩ := hs k
  have h₂ : ∫⁻ ω, φ (anchorScore N b 0 0 ω) ∂P = ∫⁻ ω, φ (G i (Y ω)) ∂P :=
    ((lG i).comp hφ).lintegral_eq.symm
  rw [h₂]
  refine eq.symm.trans_le (lintegral_mono_ae ((ae_restrict_iff' (hE k)).mpr ?_))
  filter_upwards [hle] with ω hw hk
  simp only [comp_apply,φ,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← mul_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hw i (hi' ω hk)) hθ))

lemma blocks (h : Clocks P N) (r : Time) (y : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    mgf (fun ω => anchorScore N r 0 0 ω - y) P θ ^ m ≤
      mgf (fun ω => anchorScore N (m*r) 0 0 ω - m*y) P θ := by
  have hx : mgf (anchorScore N r 0 0) P θ ^ m ≤ mgf (anchorScore N (m*r) 0 0) P θ := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact (mul_le_mul_of_nonneg_right ih mgf_nonneg).trans (high_mul h _ _ hθ)
  simp only [sub_eq_add_neg,mgf_add_const,mul_pow]
  rw [← Real.exp_natCast_mul,show (m:ℝ)*(θ * -y) = θ * -(m*y) by ring]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss
