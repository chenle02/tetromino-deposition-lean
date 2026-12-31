/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.Near.Failure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.Near
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- Combine the competitor and the fallback. The early score may have
either sign. Only its positive part is needed on the failure set. -/
lemma average (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    {v r d M m : ℝ} {A : Ω → ℝ} {E : Set Ω} (hr : 1 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1) (hm : 0 < m) (hle : m ≤ M)
    (hE : MeasurableSet E) (hp : P.real E ≤ d^2)
    (hi : Integrable A P) (ha₀ : -d ≤ ∫ ω, A ω ∂P)
    (hA : MemLp (fun ω => max (A ω) 0) 80 P) (ha : eLpNorm (fun ω => max (A ω) 0) 80 P ≤ 1)
    (hY : MemLp (Y μ N B v r) 80 P) (hy : pairNorm μ P N B v r ≤ M)
    (hsuccess : ∀ᵐ ω ∂P, ω ∉ E →
      r*v + M - chordScore μ N B r (M/r) 0 ω + m*A ω ≤ 3*d*M) :
    r*v + M - (∫ ω, chordScore μ N B r (M/r) 0 ω ∂P) ≤ 10*d*M := by
  obtain ⟨Z,hZ,hz,hout,hbad⟩ :=
    failure_cost hμ hc hr hd hd1 hm hle hE hp hA ha hY hy
  have ht : Integrable (chordScore μ N B r (M/r) 0) P :=
    (Cell.lineScore_mean hc 0 (Cell.initialWindow (chordTime μ r)) .output (M/r)).1
  have hid : Integrable (fun ω => r*v+M - chordScore μ N B r (M/r) 0 ω) P :=
    (integrable_const _).sub ht
  have h : (∫ ω, r*v+M - chordScore μ N B r (M/r) 0 ω + m*A ω ∂P) ≤
      ∫ ω, 3*d*M + Z ω ∂P := by
    refine integral_mono_ae (((integrable_const _).sub ht).add (hi.const_mul _))
      ((integrable_const _).add hZ) ?_
    filter_upwards [hbad,hsuccess] with ω hw ho
    by_cases hw' : ω ∈ E
    · exact (hw hw').trans (le_add_of_nonneg_left (by have := hm.trans_le hle; positivity))
    · rw [hout ω hw',add_zero]
      exact ho hw'
  rw [integral_add hid (hi.const_mul _),
    integral_sub (integrable_const _) ht, integral_const_mul, integral_add (integrable_const _) hZ,
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
  linarith only [h,hz,mul_le_mul_of_nonneg_left ha₀ hm.le,mul_le_mul_of_nonneg_left hle hd.le]

lemma success {s t r e d M L : ℝ} (hr : 0 < r) (hM : 0 < M)
    (he : 0 < e) (hd : 0 < d) (he' : e ≤ d) (hs : s = (1-e)*r) (ht : s+t = r)
    (hL : L ≤ d*M) (v m A G : ℝ)
    (h : (s+t)*v + m*A - L + (M/r)*((1-d)*s) ≤ G) :
    r*v + M - G + m*A ≤ 3*d*M := by
  rw [ht,hs, show M/r*((1-d)*((1-e)*r)) = M*((1-d)*(1-e)) by field_simp] at h
  linarith only [h,hL,mul_le_mul_of_nonneg_left he' hM.le,mul_nonneg (mul_nonneg hM.le hd.le) he.le]

end TetrominoDeposition.Sh.ChordEdge.Near
