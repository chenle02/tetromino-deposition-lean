/-
Le Chen. L:mix-double: the gains of the first interval at the two
endpoints do not change the covariance with the second gain at the center. The square is
expanded after both gains are restricted, and two independences and one zero mean remove the
additional terms. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Family
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Mix.Double

section Fixed

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {g j c o : Ω → ℝ}

/-- g is the restricted gain at the center, j the difference of the restricted gains at the
endpoints, c and o the inner and the outer increments of the walk. -/
structure Separate (ν : Measure Ω) (g j c o : Ω → ℝ) : Prop where
  outer : IndepFun (fun w => (o w, j w)) g ν
  inner : IndepFun (fun w => (c w, g w)) j ν
  mean : ∫ w, j w ∂ν = 0
  meas_g : AEMeasurable g ν
  meas_j : AEMeasurable j ν
  meas_c : AEMeasurable c ν

/-- Factor the product with the inner increment twice. The increment may depend on the gain at
the center. -/
lemma Separate.inner_cancel (h : Separate ν g j c o) (hg : MemLp g 2 ν)
    (hj : MemLp (fun w => j w ^ 2) 2 ν) (hi : MemLp (fun w => c w ^ 2) 2 ν) :
    MemLp (fun w => c w * j w) 2 ν ∧ covariance g (fun w => c w * j w) ν = 0 := by
  have ht : MemLp (fun w => c w * j w) 2 ν := by
    apply (memLp_two_iff_integrable_sq (h.meas_c.mul h.meas_j).aestronglyMeasurable).mpr
    simp only [Pi.mul_apply, mul_pow]
    exact hi.integrable_mul hj
  have h₁ : IndepFun c j ν := h.inner.comp measurable_fst measurable_id
  have h₂ : IndepFun (fun w => g w * c w) j ν :=
    h.inner.comp (measurable_snd.mul measurable_fst) measurable_id
  have e₁ := h₁.integral_fun_mul_eq_mul_integral h.meas_c.aestronglyMeasurable
    h.meas_j.aestronglyMeasurable
  have e₂ := h₂.integral_fun_mul_eq_mul_integral
    (h.meas_g.mul h.meas_c).aestronglyMeasurable h.meas_j.aestronglyMeasurable
  refine ⟨ht, ?_⟩
  rw [covariance_eq_sub hg ht]
  simp only [Pi.mul_apply, ← mul_assoc, e₁, e₂, h.mean, mul_zero, sub_zero]

/-- Remove the inner product. What is left is a function of the outer increment and j. -/
lemma Separate.cancel (h : Separate ν g j c o) (hg : MemLp g 2 ν)
    (hj : MemLp (fun w => j w ^ 2) 2 ν) (hi : MemLp (fun w => c w ^ 2) 2 ν)
    (hd : MemLp (fun w => (c w + o w) ^ 2) 2 ν)
    (hx : MemLp (fun w => (c w + o w + j w) ^ 2) 2 ν) :
    covariance g (fun w => (c w + o w + j w) ^ 2) ν =
      covariance g (fun w => (c w + o w) ^ 2) ν := by
  obtain ⟨ht, he⟩ := h.inner_cancel hg hj hi
  let f := fun p : ℝ × ℝ => p.2 ^ 2 + 2 * p.1 * p.2
  have hf : Measurable f :=
    (measurable_snd.pow_const (2 : ℕ)).add ((measurable_const.mul measurable_fst).mul
      measurable_snd)
  have h' : IndepFun g (fun w => (c w + o w + j w) ^ 2 - (c w + o w) ^ 2 -
      2 * (c w * j w)) ν := by
    have eq : (fun w => (c w + o w + j w) ^ 2 - (c w + o w) ^ 2 - 2 * (c w * j w)) =
        f ∘ (fun w => (o w, j w)) := by
      funext w
      simp only [f, Function.comp_apply]
      ring
    rw [eq]
    exact (h.outer.comp hf measurable_id).symm
  have hzero := h'.covariance_eq_zero hg ((hx.sub hd).sub (ht.const_mul 2))
  have eq := (covariance_sub_right hg (hx.sub hd) (ht.const_mul 2)).symm.trans hzero
  rw [covariance_sub_right hg hx hd, covariance_const_mul_right, he, mul_zero, sub_zero] at eq
  exact sub_eq_zero.mp eq

end Fixed

variable {ι : Type*} {l : Filter ι} {T : ι → ℕ} {b : ι → ℝ} {ε : ℝ}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {G J g j c o : ∀ i, Ω i → ℝ}

lemma change_gain {x : ∀ i, Ω i → ℝ} (he : 0 < ε) (hb : Between l T b)
    (hG : Growth l μ (size T b ε) G) (hx : Growth l μ (size T b ε) x)
    (hl : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) (fun i w => G i w - g i w)) :
    Negligible l T (fun i => covariance (G i) (fun w => x i w ^ 2) (μ i) -
      covariance (g i) (fun w => x i w ^ 2) (μ i)) := by
  simpa only [sub_sub_cancel] using loss_error he hb hG hx hl

/-- Compare the original covariances in three steps. -/
theorem far_cancel (he : 0 < ε) (hb : Between l T b)
    (hG : Growth l μ (size T b ε) G) (hJ : Growth l μ (size T b ε) J)
    (hd : Growth l μ (size T b ε) (fun i w => c i w + o i w))
    (hc : Growth l μ (size T b ε) c)
    (hg : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) (fun i w => G i w - g i w))
    (hj : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) (fun i w => J i w - j i w))
    (hs : ∀ᶠ i in l, Separate (μ i) (g i) (j i) (c i) (o i)) :
    Negligible l T (fun i =>
      covariance (G i) (fun w => (c i w + o i w + J i w) ^ 2) (μ i) -
        covariance (G i) (fun w => (c i w + o i w) ^ 2) (μ i)) := by
  have small {f : ∀ i, Ω i → ℝ}
      (h : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L)) f) :
      Growth l μ (size T b ε) f := (h 1 one_pos).mono (below_power he hb one_pos)
  have hg' : Growth l μ (size T b ε) g := by
    simpa only [sub_sub_cancel] using hG.sub (small hg)
  have hj' : Growth l μ (size T b ε) j := by
    simpa only [sub_sub_cancel] using hJ.sub (small hj)
  have hx := hd.add hJ
  have hy := hd.add hj'
  have hdiff : ∀ L : ℝ, 0 < L → Growth l μ (fun i => (T i : ℝ) ^ (-L))
      (fun i w => (c i w + o i w + J i w) - (c i w + o i w + j i w)) := by
    intro L hL
    simpa only [add_sub_add_left_eq_sub] using hj L hL
  have hA := change_gain he hb hG hx hg
  have hB := square_error he hb hg' hx hy hdiff
  have hC := (change_gain he hb hG hd hg).neg
  refine ((hA.add hB).add hC).congr ?_
  filter_upwards [hs, hg'.second, hj'.fourth, hc.fourth, hd.fourth, hy.fourth]
    with i hs h₁ h₂ h₃ h₄ h₅
  rw [hs.cancel h₁ h₂ h₃ h₄ h₅]
  ring

end TetrominoDeposition.Mix.Double
