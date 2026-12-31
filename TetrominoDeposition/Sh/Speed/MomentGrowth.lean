/-
Le Chen. General jars. Local comparison adapted from Cell.ReadInitial, ReadGrowth and ObserveSite.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentSlope

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

namespace Moment
variable {D : ℝ}

omit [IsProbabilityMeasure μ] in
lemma read_initial (h : Inputs μ P N M) (u : ℝ) (F : Profile ℝ → ℝ) :
    mean P N M u F 0 = F 0 := by
  have h₀ : ∀ᵐ ω ∂P, profile N M u 0 ω = 0 := by
    filter_upwards [search_event h.1] with ω hw
    funext z
    simp only [profile,Real.toNNReal_zero,scoreFromZero,← affine_height hw.1,
      flow_init reads_real hw.1.1 _ _ le_rfl,sub_self,Pi.zero_apply]
  unfold mean
  calc
    _ = ∫ _ω, F 0 ∂P := integral_congr_ae (h₀.mono fun _ he => congrArg F he)
    _ = _ := by simp

omit [IsProbabilityMeasure μ] in
lemma error_initial (h : Inputs μ P N M) (u θ a : ℝ) (F : Profile ℝ → ℝ) :
    err P N M u θ a F 0 ≤ 0 := by
  rw [err,mul_zero,read_initial h,read_initial h,expRead,sub_self]

omit [IsProbabilityMeasure μ] in
lemma read_level_step (h : Inputs μ P N M) (hc : Control μ P N M u D)
    (hf : LocalRead A F)
    (hθ : |θ| * D ≤ 1/2) (p : ℤ × Mark) :
    readLevel θ (F ∘ launch u p) ≤ readLevel θ F + 1 := by
  obtain ⟨h₀,h₁⟩ := hc.gain hf p 0 le_rfl
  rw [read_initial h,read_initial h] at h₀ h₁
  have h₂ : |(F ∘ launch u p) 0| ≤ |F 0| + D := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (F 0),le_abs_self (F 0)]
  unfold readLevel
  refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans ?_
  linarith

omit [IsProbabilityMeasure μ] in
lemma profile_nonneg (h : Inputs μ P N M) :
    ∀ᵐ ω ∂P, ∀ u t, 0 ≤ profile N M u t ω := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u t i => lineScore_nonneg hw.1 hw.2

omit [IsProbabilityMeasure μ] in
lemma profile_increases (h : Inputs μ P N M) :
    ∀ᵐ ω ∂P, ∀ u, Monotone (fun t => profile N M u t ω) := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u _ _ hst i =>
    score_time_mono hw.1 hw.2 _ .output i u (Real.toNNReal_mono hst)

def readControl (N : Ω → Counts) (M : Ω → Marks) (A : Finset ℤ) (u T C c : ℝ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ A, C * Real.exp (c * profile N M u T ω i)

omit [IsProbabilityMeasure μ] in
lemma control_int (h : Inputs μ P N M) (A : Finset ℤ) (u T C c : ℝ) :
    Integrable (readControl N M A u T C c) P := by
  unfold readControl
  exact integrable_finsetSum _ fun i _ =>
    (score_exp_int h .output u i T.toNNReal c).const_mul C

def siteMoment (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (u c T : ℝ) :=
  ∫ ω, Real.exp (c * profile N M u T ω 0) ∂P

omit [IsProbabilityMeasure μ] in
lemma control_mean (h : Inputs μ P N M) (A : Finset ℤ) (u T C c : ℝ) :
    (∫ ω, readControl N M A u T C c ω ∂P) = A.card * siteMoment P N M u c T * C := by
  have he (i : ℤ) : (∫ ω, Real.exp (c * profile N M u T ω i) ∂P) =
      siteMoment P N M u c T :=
    ((same_score h .output u T.toNNReal i).comp
      (show Measurable (fun x : ℝ => Real.exp (c*x)) by fun_prop)).integral_eq
  have hi (i : ℤ) (_ : i ∈ A) : Integrable (fun ω =>
      C * Real.exp (c * profile N M u T ω i)) P :=
    (score_exp_int h .output u i T.toNNReal c).const_mul C
  unfold readControl
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul,he,Finset.sum_const,nsmul_eq_mul]
  ring

omit [IsProbabilityMeasure μ] in
lemma error_upper (h : Inputs μ P N M) (hc : Control μ P N M u D) (hf : LocalRead A F)
    {T : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (θ a : ℝ) :
    err P N M u θ a F t ≤ A.card * siteMoment P N M u |θ| T *
      Real.exp (readLevel θ F) := by
  unfold err
  rw [← control_mean h]
  refine (sub_le_self _ (Real.exp_pos _).le).trans
    (integral_mono_ae ((((hc.formula hf).2 θ).2 t ht₀).1) (control_int h _ _ _ _ _) ?_)
  filter_upwards [profile_nonneg h,profile_increases h] with ω hn hm
  obtain ⟨i,hi,hb⟩ := hf.height _ (hn u t)
  refine le_trans ?_ (control_le A (Real.exp_pos _).le (abs_nonneg θ) (hm u ht) hi)
  simp only [expRead,← Real.exp_add,readLevel,Real.exp_le_exp,← mul_add]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

lemma moment_comparison (h : Inputs μ P N M) (hc : Control μ P N M u D) (hD : 1 ≤ D)
    (hf : LocalRead A F)
    (hθ : |θ| ≤ 1/(2 * D)) (ht : 0 ≤ t) :
    mean P N M u (expRead θ F) t ≤
      Real.exp (θ * mean P N M u F ((1+D*θ)*t)) := by
  obtain ⟨hθ',hp⟩ := rescale_pos hD hθ
  let a := 1+D*θ
  have hcmp : Barrier.ReadComparison μ u (err P N M u θ a) (readLevel θ) := by
    refine ⟨hc.stable, fun _ => error_initial h _ _ _ _,fun hg => read_level_step h hc hg hθ',?_,
      fun hg => error_derivative hc hg hθ' hp⟩
    intro T
    refine ⟨siteMoment P N M u |θ| T,integral_nonneg fun _ => (Real.exp_pos _).le,
      fun hg _ ht₀ ht => error_upper h hc hg ht₀ ht _ _⟩
  exact sub_nonpos.mp (hcmp.nonpos hf ht)

end Moment
end TetrominoDeposition.Sh.Speed
