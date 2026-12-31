/-
Le Chen. P:sh-chord B2. One drift estimate for both signs, using only the two marginal reach
laws. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Reach

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

variable {R L' U : Ω → ℝ} {s : ℝ}

/-- Pay the two reach errors once, even when the selected output and
the success event are dependent on the reaches. -/
lemma drift (hR : Radius P r R) (hL : Radius P r L') (hi : Integrable U P)
    (hb : ∀ᵐ ω ∂P, -L' ω ≤ U ω ∧ U ω ≤ R ω) (hs : s = -1 ∨ s = 1)
    (hr : 0 < r) (ha : -1 ≤ a) (hw : AtLeast P η fun ω => a*r ≤ s*U ω) :
    (-1 + (a+1)*η) * r - 4 * Real.sqrt r ≤ s * ∫ ω, U ω ∂P := by
  obtain ⟨E,hm,hp,hg⟩ := hw
  let V := E.indicator (fun _ => (a+1)*r)
  have hv : Integrable V P := (integrable_const _).indicator hm
  have h1 : Integrable (fun ω => -r + V ω) P := (integrable_const _).add hv
  have h2 : Integrable (fun ω => -r + V ω - |R ω-r|) P := h1.sub hR.gap
  have h0 : Integrable (fun ω => -r + V ω - |R ω-r| - |L' ω-r|) P := h2.sub hL.gap
  have he : (∫ ω, -r + V ω - |R ω-r| - |L' ω-r| ∂P) ≤ ∫ ω, s * U ω ∂P := by
    refine integral_mono_ae h0 (hi.const_mul s) ?_
    filter_upwards [hb] with ω ho
    by_cases hh : ω ∈ E
    · rw [show V ω = (a+1)*r from indicator_of_mem hh _]
      linarith [hg ω hh,abs_nonneg (R ω-r),abs_nonneg (L' ω-r)]
    · rw [show V ω = 0 from indicator_of_notMem hh _]
      rcases hs with rfl | rfl
      · linarith [ho.2,le_abs_self (R ω-r),abs_nonneg (L' ω-r)]
      · linarith [ho.1,le_abs_self (L' ω-r),abs_nonneg (R ω-r)]
  rw [integral_sub h2 hL.gap,integral_sub h1 hR.gap,integral_add (integrable_const _) hv,
    integral_const,probReal_univ,one_smul,integral_const_mul] at he
  have hv' : (∫ ω, V ω ∂P) = P.real E * ((a+1)*r) := by
    unfold V
    rw [integral_indicator_const _ hm,smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (show 0 ≤ a+1 by linarith) hr.le)
  linarith [hR.fluct,hL.fluct]

lemma cheap (hR : Radius P r R) (hL : Radius P r L') {Y : Ω → ℝ}
    (hi : Integrable Y P) (hm : (∫ ω, Y ω ∂P) ≤ M)
    (hu : AEStronglyMeasurable U P)
    (hb : ∀ᵐ ω ∂P, ‖U ω‖ ≤ Y ω + (2*A*M/r) * (R ω + L' ω)) (hr : 0 < r) :
    Integrable U P ∧ (∫ ω, U ω ∂P) ≤ (1+4*A)*M := by
  have hsum : Integrable (fun ω => R ω + L' ω) P := hR.int.add hL.int
  have hv : Integrable (fun ω => Y ω + (2*A*M/r) * (R ω + L' ω)) P :=
    hi.add (hsum.const_mul (2*A*M/r))
  have hi' := hv.mono' hu hb
  refine ⟨hi',(integral_mono_ae hi' hv ?_).trans ?_⟩
  · exact hb.mono fun _ hw => (le_abs_self _).trans hw
  · rw [integral_add hi (hsum.const_mul _),integral_const_mul,integral_add hR.int hL.int,
      hR.mean,hL.mean]
    field_simp
    nlinarith

end TetrominoDeposition.Sh.ChordEdge.Joining
