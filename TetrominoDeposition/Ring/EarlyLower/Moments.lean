/-
Le Chen. Centring the column and comparing second and fourth moments. Book L:rc-early, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Target
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

private lemma norm_le_four (hx : MemLp X 4 P) {p : ℝ≥0∞} (hp : p ≤ 4) :
    lpNorm X p P ≤ lpNorm X 4 P :=
  ENNReal.toReal_mono hx.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)

lemma second_fourth (hx : MemLp X 4 P) :
    let f := fun ω => X ω - ∫ ξ, X ξ ∂P
    MemLp f 4 P ∧ Real.sqrt (variance X P) ≤ lpNorm f 4 P := by
  intro f
  have hf : MemLp f 4 P := hx.sub (memLp_const _)
  refine ⟨hf,?_⟩
  calc
    Real.sqrt (variance X P) = lpNorm f 2 P := by
      rw [variance_eq_integral hx.aemeasurable, Real.sqrt_eq_rpow,
        lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
          hf.aestronglyMeasurable]
      simp only [f,ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]
    _ ≤ lpNorm f 4 P := norm_le_four hf (by norm_num)

/-- A fourth norm about a deterministic reference controls the bias
and costs at most a factor two when centring at the expectation. -/
lemma centre_fourth (a D : ℝ) (hx : MemLp (fun ω => X ω - a) 4 P)
    (hb : lpNorm (fun ω => X ω - a) 4 P ≤ D) :
    MemLp X 4 P ∧ a - D ≤ ∫ ω, X ω ∂P ∧
      lpNorm (fun ω => X ω - ∫ ξ, X ξ ∂P) 4 P ≤ 2*D := by
  let f := fun ω => X ω - a
  have hm : MemLp X 4 P := by
    simpa only [Pi.add_def,sub_add_cancel] using hx.add (memLp_const a)
  have hi : (∫ ω, f ω ∂P) = (∫ ω, X ω ∂P) - a := by
    unfold f
    rw [integral_sub (hm.integrable (by norm_num)) (integrable_const _)]
    simp
  have hmean : ‖∫ ω, f ω ∂P‖ ≤ D := by
    refine (norm_integral_le_integral_norm f).trans ?_
    rw [← lpNorm_one_eq_integral_norm hx.aestronglyMeasurable]
    exact (norm_le_four hx (by norm_num)).trans hb
  refine ⟨hm,?_,?_⟩
  · rw [hi,Real.norm_eq_abs] at hmean
    linarith only [(abs_le.mp hmean).1]
  · have he : (fun ω => X ω - ∫ ξ, X ξ ∂P) = f - (fun _ => ∫ ω, f ω ∂P) := by
      funext ω
      rw [Pi.sub_apply,hi]
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [he,two_mul]
    refine (lpNorm_sub_le hx (by norm_num)).trans (add_le_add hb ?_)
    rw [lpNorm_const' (by norm_num) ENNReal.ofNat_ne_top]
    simpa using hmean

end TetrominoDeposition.Ring.Early
