/-
Le Chen. An independent centred error adds its variance to a squared deficit bound. Book,
Chapter 14.
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U V W : Ω → ℝ} {a : ℝ}

lemma flat_positive_square {x y : ℝ} (h : x ≤ y) : max x 0 ^ 2 ≤ y^2 :=
  (pow_le_pow_left₀ (le_max_right x 0)
    (max_le (h.trans (le_abs_self y)) (abs_nonneg y)) 2).trans_eq (sq_abs y)

private lemma centred_square_add (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (hi : IndepFun U V P) (hm : (∫ ω, U ω ∂P) = 0) :
    (∫ ω, (U ω + V ω)^2 ∂P) = (∫ ω, U ω ^ 2 ∂P) + ∫ ω, V ω ^ 2 ∂P := by
  have hprod := hi.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable hv.aestronglyMeasurable
  rw [hm,zero_mul] at hprod
  have hmul : Integrable (fun ω => U ω * V ω) P := hu.integrable_mul hv
  have ha : Integrable (fun ω => U ω^2 + V ω^2) P :=
    hu.integrable_sq.add hv.integrable_sq
  have he : (fun ω => (U ω + V ω)^2) =
      (fun ω => U ω^2 + V ω^2 + 2*(U ω * V ω)) := by
    funext ω
    ring
  rw [he,integral_add ha (hmul.const_mul 2),integral_add hu.integrable_sq hv.integrable_sq,
    integral_const_mul,hprod,mul_zero,add_zero]

/-- Replace the old deficit by its positive part before adding a fresh
centred error. This keeps the cross term centred. -/
lemma flat_join_square [IsProbabilityMeasure P]
    (hu : MemLp U 2 P) (hv : MemLp V 2 P) (hw : MemLp W 2 P)
    (hi : IndepFun U V P) (hm : (∫ ω, U ω ∂P) = a) (hs : ∀ᵐ ω ∂P, U ω + V ω ≤ W ω)
    (b : ℝ) :
    (∫ ω, max (a+b-W ω) 0 ^ 2 ∂P) ≤
      (∫ ω, (U ω-a)^2 ∂P) + ∫ ω, max (b-V ω) 0 ^ 2 ∂P := by
  let F := fun ω => a - U ω
  let G := fun ω => max (b - V ω) 0
  have hf : MemLp F 2 P := (memLp_const a).sub hu
  have hg : MemLp G 2 P := ((memLp_const b).sub hv).pos_part
  have hfg : IndepFun F G P := hi.comp
    (show Measurable (fun x : ℝ => a-x) from measurable_const.sub measurable_id)
    (show Measurable (fun x : ℝ => max (b-x) 0) from
      (measurable_const.sub measurable_id).max measurable_const)
  have hf₀ : (∫ ω, F ω ∂P) = 0 := by
    unfold F
    rw [integral_sub (integrable_const a) (hu.integrable (by norm_num)),hm,
      integral_const,probReal_univ,one_smul,sub_self]
  have he := centred_square_add hf hg hfg hf₀
  have hf' : (fun ω => F ω ^ 2) = (fun ω => (U ω-a)^2) := by
    funext ω
    exact sub_sq_comm _ _
  rw [hf'] at he
  refine le_trans ?_ he.le
  refine integral_mono_ae ((memLp_const (a+b)).sub hw).pos_part.integrable_sq
    (hf.add hg).integrable_sq ?_
  filter_upwards [hs] with ω hω
  exact flat_positive_square (show a+b-W ω ≤ a-U ω + max (b-V ω) 0 by
    linarith only [hω,le_max_left (b-V ω) 0])

end TetrominoDeposition.Ages.Diagram
