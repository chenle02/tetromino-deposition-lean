/-
T:sh-order K2b2. Local observations at bounded horizons. Adapted from the project's
Cell/ReadControl, ControlSquare and FixedObservation. Book, Chapter 14. Physical time on the
line.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentTarget
public import TetrominoDeposition.Cell.GeneratorDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Speed.GeneratorProof
open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {A : Finset ℤ} {i : ℤ} {G : Profile ℝ → ℝ}

lemma field_ae (h : Inputs μ P N B) (u t : ℝ) :
    AEMeasurable (profile N B u t) P :=
  (sampleProfile_meas u t).comp_aemeasurable (score_field_law h 0).aemeasurable_snd

lemma field_nonneg (h : Inputs μ P N B) :
    ∀ᵐ ω ∂P, ∀ u t, 0 ≤ profile N B u t ω := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u t i => lineScore_nonneg hw.1 hw.2

lemma field_mono (h : Inputs μ P N B) :
    ∀ᵐ ω ∂P, ∀ u, Monotone (fun t => profile N B u t ω) := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u _ _ hst i =>
    score_time_mono hw.1 hw.2 _ .output i u (Real.toNNReal_mono hst)

def envelope (N : Ω → Counts) (B : Ω → Marks) (A : Finset ℤ) (u T C c : ℝ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ A, C * Real.exp (c * profile N B u T ω i)

lemma envelope_int (h : Inputs μ P N B) (A : Finset ℤ) (u T C c : ℝ) :
    Integrable (envelope N B A u T C c) P := by
  unfold envelope
  exact integrable_finsetSum _ fun i _ =>
    (score_exp_int h .output u i T.toNNReal c).const_mul C

lemma domination (hg : LocalTest A G) (h : Inputs μ P N B) (u T : ℝ) :
    ∃ D : Ω → ℝ, Integrable D P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, let y := G (profile N B u t ω)
        |y| ≤ D ω ∧ y^2 ≤ D ω := by
  obtain ⟨C,c,hC,hc,hb⟩ := hg.bound
  let D := envelope N B A u T (C^2) (2*c)
  refine ⟨fun ω => 1 + D ω,(integrable_const _).add (envelope_int h _ _ _ _ _),?_⟩
  filter_upwards [field_nonneg h,field_mono h] with ω hp hm
  intro t ht
  obtain ⟨i,hi,hg'⟩ := hb _ (hp u t)
  have hs : G (profile N B u t ω) ^ 2 ≤ D ω := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hg' 2
    rw [sq_abs,mul_pow,← Real.exp_natCast_mul] at he
    norm_num only [Nat.cast_ofNat] at he
    rw [← mul_assoc] at he
    exact he.trans (control_le A (sq_nonneg _) (by positivity) (hm u ht) hi)
  dsimp only
  constructor
  · nlinarith [sq_abs (G (profile N B u t ω)),
      sq_nonneg (|G (profile N B u t ω)|-1)]
  · linarith

lemma integrable_test (hg : LocalTest A G) (h : Inputs μ P N B) (u t : ℝ) :
    Integrable (G ∘ profile N B u t) P := by
  obtain ⟨D,hi,hb⟩ := domination hg h u t
  apply hi.mono' (hg.measurable.comp_aemeasurable (field_ae h u t)).aestronglyMeasurable
  filter_upwards [hb] with ω he
  rw [Real.norm_eq_abs]
  exact (he t le_rfl).1

lemma fixed_output {n : Counts} {b : Marks} {a : Time} (hn : good n)
    (ha : ∀ j, ¬ring n j a) (u : ℝ) :
    ∀ᶠ v in 𝓝 a, lineScore n b i (initialWindow v) .output u =
      lineScore n b i (initialWindow a) .output u := by
  simp only [← affine_height hn]
  rw [← nhdsLT_sup_nhdsGE,← nhdsGT_sup_nhdsWithin_singleton,eventually_sup,eventually_sup]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [quiet_left hn.1 b i a,self_mem_nhdsWithin] with v hv hlt
    apply congrArg (· - u * i)
    refine flow_quiet reads_real hn _ _ (le_of_lt hlt) ?_
    intro r hr hc
    rcases hr.2.eq_or_lt with rfl|he
    · obtain ⟨j, _, hf, _⟩ := hc
      exact ha j hf.1
    · exact hv r ⟨hr.1,he⟩ hc
  · filter_upwards [quiet_right hn.1 b i a,self_mem_nhdsWithin] with v hv hlt
    exact congrArg (· - u * i) (flow_quiet reads_real hn _ _ (le_of_lt hlt) hv).symm
  · simp

lemma continuous_mean (hg : LocalTest A G) (h : Inputs μ P N B) (u : ℝ) :
    Continuous (mean P N B u G) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨D,hi,hb⟩ := domination hg h u (t+1)
  refine continuousAt_of_dominated (F:=fun t => G ∘ profile N B u t)
    (.of_forall fun r => (integrable_test hg h u r).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with v hv
    filter_upwards [hb] with ω hx
    simpa only [comp_apply,Real.norm_eq_abs] using (hx v (le_of_lt hv)).1
  · have hn : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i t.toNNReal :=
      ae_all_iff.mpr fun i => quiet_at h.1 i t.toNNReal
    filter_upwards [hn,search_event h.1] with ω hw he
    apply tendsto_nhds_of_eventually_eq
    have hall := A.finite_toSet.eventually_all.mpr
      (fun i _ => fixed_output (i:=i) (b:=B ω) he.1 hw u)
    filter_upwards [(continuous_real_toNNReal.tendsto t).eventually hall] with v hv
    exact hg.agrees _ _ fun i hi => hv i hi

end TetrominoDeposition.Sh.Speed.GeneratorProof
