/-
Le Chen. Cancellation for the restricted gains and the inner walk increment. Book, Chapter 16.
-/
module

public import Mathlib.Probability.Independence.Integration
public import TetrominoDeposition.Endgame.TripleFarProducts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Far

open Graphical

variable {ν : Gaussian.Law} {D : ℝ≥0}

/-- Only finiteness is needed for this part of the walk. -/
lemma walk_fourth (hw : Gaussian.Walk ν D) (k : ℕ) :
    MemLp (fun X : Profile ℝ => X k - X (-(k : ℤ))) 4 ν := by
  have hu (i : ℤ) : MemLp (fun X : Profile ℝ => X (i + 1) - X i) 4 ν :=
    (hw.2.2 i).memLp (memLp_id_gaussianReal' 4 (by simp))
  induction k with
  | zero => simp
  | succ k ih =>
    refine (((hu k).add ih).add (hu (-(↑(k + 1 : ℕ) : ℤ)))).ae_eq
      (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one,
      show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring]
    ring

variable {Λ : Measure FarSample}

lemma inner_square {M : Measure MiddleSample} {r : ℕ}
    (hw : Gaussian.Walk ν D) (hm : M.map (fun s => s.2.1) = ν)
    (h : Λ.map (fun s => (s.1, s.2.1)) = M.map (readEnds r)) :
    MemLp (fun s => s.2.1 ^ 2) 2 Λ := by
  have h₄ : MemLp (fun s : FarSample => s.2.1) (↑(4 : ℕ)) Λ := by
    have hi : MemLp (fun p : (Middle → ℝ) × ℝ => p.2) 4
        (Λ.map (fun s => (s.1, s.2.1))) := by
      rw [h, memLp_map_measure_iff measurable_snd.aestronglyMeasurable
        (measurable_readEnds r).aemeasurable]
      have hx := walk_fourth hw (r / 2)
      rw [← hm] at hx
      exact hx.comp_of_map measurable_snd.fst.aemeasurable
    norm_num
    exact hi.comp_of_map (measurable_fst.prodMk measurable_snd.fst).aemeasurable
  apply (memLp_two_iff_integrable_sq
    (measurable_snd.fst.pow_const (2 : ℕ)).aestronglyMeasurable).mpr
  have hh := h₄.integrable_norm_pow (by decide)
  simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using hh

variable [IsProbabilityMeasure Λ]

/-- Factor the product with the inner increment twice. The increment
may depend on the gain at the center. -/
lemma inner_cancel (hg : MemLp cutG 2 Λ) (hj : MemLp (fun s => cutJ s ^ 2) 2 Λ)
    (hi : MemLp (fun s => s.2.1 ^ 2) 2 Λ)
    (h : IndepFun (fun s : FarSample => (s.2.1, cutG s)) cutJ Λ)
    (hz : (∫ s, cutJ s ∂Λ) = 0) :
    MemLp (fun s => s.2.1 * cutJ s) 2 Λ ∧
      covariance cutG (fun s => s.2.1 * cutJ s) Λ = 0 := by
  have hm : Measurable (fun s : FarSample => s.2.1) := measurable_snd.fst
  have ht : MemLp (fun s => s.2.1 * cutJ s) 2 Λ := by
    apply (memLp_two_iff_integrable_sq (hm.mul measurable_cutJ).aestronglyMeasurable).mpr
    simp only [Pi.mul_apply, mul_pow]
    exact hi.integrable_mul hj
  have h₁ : IndepFun (fun s => s.2.1) cutJ Λ := h.comp measurable_fst measurable_id
  have h₂ : IndepFun (fun s => cutG s * s.2.1) cutJ Λ :=
    h.comp (measurable_snd.mul measurable_fst) measurable_id
  have e₁ := h₁.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable
    measurable_cutJ.aestronglyMeasurable
  have e₂ := h₂.integral_fun_mul_eq_mul_integral
    (measurable_cutG.mul hm).aestronglyMeasurable measurable_cutJ.aestronglyMeasurable
  refine ⟨ht, ?_⟩
  rw [covariance_eq_sub hg ht]
  simp only [Pi.mul_apply, ← mul_assoc, e₁, e₂, hz, mul_zero, sub_zero]

/-- Remove the inner product, leaving a function of the outer increment
and the restricted endpoint difference. Their joint independence from
the center gain gives the other cancellation. -/
lemma cancel (hg : MemLp cutG 2 Λ) (hj : MemLp (fun s => cutJ s ^ 2) 2 Λ)
    (hi : MemLp (fun s => s.2.1 ^ 2) 2 Λ) (hd : MemLp (fun s => delta s ^ 2) 2 Λ)
    (hx : MemLp (fun s => (delta s + cutJ s) ^ 2) 2 Λ)
    (h₁ : IndepFun (fun s : FarSample => (outer s, cutJ s)) cutG Λ)
    (h₂ : IndepFun (fun s : FarSample => (s.2.1, cutG s)) cutJ Λ)
    (hz : (∫ s, cutJ s ∂Λ) = 0) :
    covariance cutG (fun s => (delta s + cutJ s) ^ 2) Λ =
      covariance cutG (fun s => delta s ^ 2) Λ := by
  obtain ⟨ht, he⟩ := inner_cancel hg hj hi h₂ hz
  let f := fun p : ℝ × ℝ => p.2 ^ 2 + 2 * p.1 * p.2
  have hf : Measurable f :=
    (measurable_snd.pow_const (2 : ℕ)).add ((measurable_const.mul measurable_fst).mul
      measurable_snd)
  have h : IndepFun cutG (fun s => (delta s + cutJ s) ^ 2 - delta s ^ 2 -
      2 * (s.2.1 * cutJ s)) Λ := by
    have eq : (fun s : FarSample => (delta s + cutJ s) ^ 2 - delta s ^ 2 -
        2 * (s.2.1 * cutJ s)) = f ∘ (fun s => (outer s, cutJ s)) := by
      funext s
      simp only [f, Function.comp_apply, outer, delta]
      ring
    rw [eq]
    exact (h₁.comp hf measurable_id).symm
  have hzero := h.covariance_eq_zero hg ((hx.sub hd).sub (ht.const_mul 2))
  have eq := (covariance_sub_right hg (hx.sub hd) (ht.const_mul 2)).symm.trans hzero
  rw [covariance_sub_right hg hx hd, covariance_const_mul_right, he, mul_zero, sub_zero] at eq
  exact sub_eq_zero.mp eq

end TetrominoDeposition.Endgame.Triple.Far
