/-
Le Chen. Differentiate twice under a common integrable bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureKernel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g a b : Ω → ℝ}

def transform (μ : Measure Ω) (g a b : Ω → ℝ) (p : ℝ) :=
  ∫ w, kernel (g w) (a w) (b w) p ∂μ

structure Dominated (μ : Measure Ω) (g a b : Ω → ℝ) : Prop where
  mg : Measurable g
  ma : Measurable a
  mb : Measurable b
  int : Integrable (fun w => guardExp (g w) (a w) (b w)) μ

lemma Dominated.meas (h : Dominated μ g a b) (p : ℝ) :
    Measurable (fun w => kernel (g w) (a w) (b w) p) := by
  have mg := h.mg
  have ma := h.ma
  have mb := h.mb
  unfold kernel
  fun_prop

lemma Dominated.meas₁ (h : Dominated μ g a b) (p : ℝ) :
    Measurable (fun w => kernel₁ (g w) (a w) (b w) p) :=
  (h.meas p).mul (h.ma.sub (h.mb.mul measurable_const))

lemma Dominated.meas₂ (h : Dominated μ g a b) (p : ℝ) :
    Measurable (fun w => kernel₂ (g w) (a w) (b w) p) :=
  (h.meas p).mul (((h.ma.sub (h.mb.mul measurable_const)).pow_const 2).sub h.mb)

lemma Dominated.integrable (h : Dominated μ g a b) {p : ℝ} (hp : |p| ≤ 1) :
    Integrable (fun w => kernel (g w) (a w) (b w) p) μ :=
  h.int.mono' (h.meas p).aestronglyMeasurable
    (ae_of_all _ fun _ => (kernel_bounds _ _ _ p hp).1)

lemma Dominated.first (h : Dominated μ g a b) {p : ℝ} (hp : |p| < 1) :
    Integrable (fun w => kernel₁ (g w) (a w) (b w) p) μ ∧
    HasDerivAt (transform μ g a b) (∫ w, kernel₁ (g w) (a w) (b w) p ∂μ) p := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => kernel (g w) (a w) (b w) x)
    (F' := fun x w => kernel₁ (g w) (a w) (b w) x)
    (Ioo_mem_nhds (abs_lt.mp hp).1 (abs_lt.mp hp).2)
    (Eventually.of_forall fun x => (h.meas x).aestronglyMeasurable)
    (h.integrable hp.le) (h.meas₁ p).aestronglyMeasurable
    (ae_of_all _ fun w x hx => (kernel_bounds _ _ _ x (abs_lt.mpr hx).le).2.1)
    h.int (ae_of_all _ fun w x _ => kernel_deriv _ _ _ x)

lemma Dominated.second (h : Dominated μ g a b) :
    Integrable (fun w => g w * (a w ^ 2 - b w)) μ ∧
    HasDerivAt (deriv (transform μ g a b)) (∫ w, g w * (a w ^ 2 - b w) ∂μ) 0 := by
  have hz : |(0 : ℝ)| < 1 := by norm_num
  have h₂ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => kernel₁ (g w) (a w) (b w) x)
    (F' := fun x w => kernel₂ (g w) (a w) (b w) x)
    (Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2)
    (Eventually.of_forall fun x => (h.meas₁ x).aestronglyMeasurable)
    (h.first hz).1 (h.meas₂ 0).aestronglyMeasurable
    (ae_of_all _ fun w x hx => (kernel_bounds _ _ _ x (abs_lt.mpr hx).le).2.2)
    h.int (ae_of_all _ fun w x _ => kernel₁_deriv _ _ _ x)
  have he : deriv (transform μ g a b) =ᶠ[𝓝 0]
      (fun x => ∫ w, kernel₁ (g w) (a w) (b w) x ∂μ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with x hx
    exact (h.first (abs_lt.mpr hx)).2.deriv
  simpa [kernel₂, kernel] using And.intro h₂.1 (h₂.2.congr_of_eventuallyEq he)

end TetrominoDeposition.Endgame.Curvature
