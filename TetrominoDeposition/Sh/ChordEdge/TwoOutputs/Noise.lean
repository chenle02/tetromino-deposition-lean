/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Increment
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Ring.ColourMoment.Scalar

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

/- Subtract errors on the same interval, with no independence assumption. -/
omit [IsProbabilityMeasure P] in
lemma noise {X Y : Ω → ℝ} {M τ : ℝ} (hM : 0 < M)
    (hx : Integrable (fun ω => (X ω)^2) P) (hy : Integrable (fun ω => (Y ω)^2) P)
    (hm : AEStronglyMeasurable X P) (hn : AEStronglyMeasurable Y P)
    (ha : (∫ ω, (X ω)^2 ∂P) ≤ (τ*M)^2) (hb : (∫ ω, (Y ω)^2 ∂P) ≤ (τ*M)^2) :
    let f := fun ω => ((X ω - Y ω)/M)^2
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ 4*τ^2 := by
  let g := fun ω => 2 * ((X ω)^2+(Y ω)^2) / M^2
  have hg : Integrable g P := ((hx.add hy).const_mul _).div_const _
  have hl (ω : Ω) : ((X ω - Y ω)/M)^2 ≤ g ω := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (X ω+Y ω)]) (sq_nonneg M)
  have hi : Integrable (fun ω => ((X ω - Y ω)/M)^2) P := by
    refine hg.mono' (((hm.aemeasurable.sub hn.aemeasurable).div_const M).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hl ω
  refine ⟨hi,(integral_mono hi hg hl).trans ?_⟩
  unfold g
  rw [integral_div,integral_const_mul,integral_add hx hy,div_le_iff₀ (by positivity : 0 < M^2)]
  linarith only [ha,hb]

lemma quartic {X Y : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hx : MemLp X 4 P) (hy : MemLp Y 4 P)
    (ha : (∫ ω, (X ω)^4 ∂P) ≤ 2*M^4) (hb : (∫ ω, (Y ω)^4 ∂P) ≤ 2*M^4) :
    let f := fun ω => ((X ω - Y ω)/M)
    Integrable (fun ω => (f ω)^2) P ∧ Integrable (fun ω => (f ω)^4) P ∧
      (∫ ω, (f ω)^4 ∂P) ≤ 32 := by
  have hi := Ring.ColourMoment.integrable_fourth (hx.sub hy)
  have hi₂ := ((hx.sub hy).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have h₁ := Ring.ColourMoment.integrable_fourth hx
  have h₂ := Ring.ColourMoment.integrable_fourth hy
  have h : (∫ ω, (X ω-Y ω)^4 ∂P) ≤ ∫ ω, 8*((X ω)^4 + (Y ω)^4) ∂P := by
    refine integral_mono (f := fun ω => (X ω-Y ω)^4) (g := fun ω => 8*((X ω)^4 + (Y ω)^4)) hi ((h₁.add h₂).const_mul _) ?_
    intro ω
    change (X ω-Y ω)^4 ≤ _
    linarith only [sq_nonneg ((X ω)^2-(Y ω)^2),sq_nonneg ((X ω+Y ω)^2)]
  rw [integral_const_mul,integral_add h₁ h₂] at h
  dsimp only
  simp only [div_pow]
  refine ⟨hi₂.div_const _,hi.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ (by positivity : 0 < M^4)]
  linarith only [ha,hb,h]

omit [IsProbabilityMeasure μ] in
lemma read_same (hc : Inputs μ P N B) {χ : Counts × Marks → ℤ × ℤ}
    (hm : Measurable χ) (t : Time) (i j : ℤ) :
    IdentDistrib (readChoice χ t i N B) (readChoice χ t j N B) P P := by
  have h := (Cell.catalogue_input_shift hc i).trans (Cell.catalogue_input_shift hc j).symm
  exact h.comp (hm.comp (measurable_stopped t))

omit [IsProbabilityMeasure P] in
lemma mean_gap {X Y : Ω → ℝ} (h : IdentDistrib X Y P P)
    (hx : Integrable X P) (hy : Integrable Y P) (M : ℝ) :
    Integrable (fun ω => (X ω-Y ω)/M) P ∧ (∫ ω, (X ω-Y ω)/M ∂P) = 0 := by
  refine ⟨(hx.sub hy).div_const _,?_⟩
  rw [integral_div,integral_sub hx hy,h.integral_eq,sub_self,zero_div]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
