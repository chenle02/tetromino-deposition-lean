/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Iteration

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

variable {r M v ε τ C D A : ℝ} {χ : Counts × Marks → ℤ × ℤ}

/-- Choose an integer separation within one site of the centre.
The initial loss in the quadratic separation term is at most 2 A². -/
lemma centre (hD : 1 ≤ D) (hr : 2 ≤ r) (A : ℝ) :
    ∃ j : ℤ, 1 + |(j:ℝ)-0| / r ≤ 2+2*D ∧
      -(2*A^2) ≤ barrier A (sep D r 0 j) 0 := by
  let j := ⌈2*D*r⌉
  have hr' : 0 < r := by linarith
  have hj : 2*D*r ≤ j := Int.le_ceil _
  have hj' : (j:ℝ) < 2*D*r+1 := Int.ceil_lt_add_one _
  have hd : 0 < D := by linarith
  have hj₀ : 0 ≤ (j:ℝ) := (by positivity : 0 ≤ 2*D*r).trans hj
  have h₁ : 2*D ≤ j/r := (le_div_iff₀ hr').mpr hj
  have h₂ : (j:ℝ)/r ≤ 2*D+1/2 := (div_le_iff₀ hr').mpr (by linarith)
  refine ⟨j,by rw [sub_zero,abs_of_nonneg hj₀]; linarith,?_⟩
  have h₃ : (sep D r 0 j)^2 ≤ (1/2:ℝ)^2 := by
    simp only [sep, Int.cast_zero, sub_zero]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [barrier, pow_two (0:ℝ), mul_zero, abs_zero, mul_zero, min_self]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg A)]

/-- At a deterministic old age, a large one-step flat variance would
force a large height separation or a large total mean shortfall. -/
lemma charge (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hD : 1 ≤ D)
    (hr : 0 < r) (hM : 0 < M) (hw : NearAt μ P N B v M r τ χ)
    (hA : 0 < A) (hl : 32/A^2 ≤ ε^2/8) (ht : (5+32*A^2)*τ^2 ≤ ε^2/8)
    (hact : Active μ P N B χ D r M ε τ) (n : ℕ) (hn₁ : 4*A^2 ≤ n*(ε^2/8))
    (hn₂ : n*(ε^2/8) ≤ 8*A^2) (j : ℤ) (hj : -(2*A^2) ≤ barrier A (sep D r 0 j) 0)
    (s : ℝ) (hs : 0 ≤ s) :
    2*A^2*M ≤ 8*A * (∫ ω, separation μ N B (n*r) j 0 s ω ∂P) +
      16*A * (avg μ P N B (s+n*r) - avg μ P N B s - n*(r*v - τ*M)) := by
  have h := (iterate hμ hc hD hr hM hw hA hl ht hact hs n hn₂).2 0 j 0
  have e : diff μ P N B M (s+n*r) 0 j 0 = (∫ ω, separation μ N B (n*r) j 0 s ω ∂P)/M := by
    simp only [diff,zero_add,abs_div,abs_of_pos hM,integral_div,separation]
  rw [e, ← mul_div_assoc (8*A), ← mul_div_assoc (16*A), ← add_div, le_div_iff₀ hM] at h
  linarith only [h,mul_le_mul_of_nonneg_right hj hM.le,mul_le_mul_of_nonneg_right hn₁ hM.le]

lemma averaged {H : ℝ} (hH : 0 < H) (hA : 0 < A) (hM : 0 < M)
    (hC : 0 < C) {n : ℕ} (hn : n*τ ≤ 1) {L : ℝ} (hL : L ≤ 2+2*D)
    {F G : ℝ → ℝ} (hi : IntegrableOn F (Icc 0 H) volume) (hj : IntegrableOn G (Icc 0 H) volume)
    (hf : (∫ s in Icc 0 H, F s) / H ≤ C*M*L)
    (hg : (∫ s in Icc 0 H, G s) / H ≤ n*r*v + M)
    (hc : ∀ s ∈ Icc 0 H, 2*A^2*M ≤ 8*A * F s + 16*A * (G s - n*(r*v - τ*M))) :
    2*A ≤ 8*C*(2+2*D)+32 := by
  let K := n*(r*v - τ*M)
  have hk : IntegrableOn (fun _ : ℝ => K) (Icc 0 H) volume := integrableOn_const (by simp)
  have hsub : IntegrableOn (fun s => G s-K) (Icc 0 H) volume := hj.sub hk
  have hm : (∫ _ in Icc 0 H, 2*A^2*M) ≤ ∫ s in Icc 0 H, 8*A*F s + 16*A*(G s-K) := by
    refine integral_mono_ae (integrableOn_const (by simp))
      ((Integrable.const_mul hi (8*A)).add (Integrable.const_mul hsub (16*A))) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H))]
      with u hu
    exact hc u hu
  rw [setIntegral_const,integral_add (Integrable.const_mul hi _) (Integrable.const_mul hsub _),integral_const_mul,
    integral_const_mul,integral_sub hj hk,setIntegral_const,
    Real.volume_real_Icc_of_le hH.le,sub_zero,smul_eq_mul,smul_eq_mul] at hm
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mp
    (hf.trans (mul_le_mul_of_nonneg_left hL (by positivity)))) (by positivity : 0 ≤ 8*A)
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mp hg) (by positivity : 0 ≤ 16*A)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A*M*H)
  unfold K at hm
  linarith only [hm,h₁,h₂,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 16*A*M*H)]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
