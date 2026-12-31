/-
Le Chen. Proof of L:exit-band, sixth part: mean and square of the model
height after a short step. J is one if the site rings, D is the increment of its noise. Book,
Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandNumbers
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Mix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- What a short step reads: the three heights before it, whether the site rings, the noise. -/
structure StepInput (P : Measure Ω) (h a b J D : Ω → ℝ) (p q : ℝ) : Prop where
  mh : Measurable h
  ma : Measurable a
  mb : Measurable b
  mJ : Measurable J
  mD : Measurable D
  Lh : MemLp h 2 P
  La : MemLp a 2 P
  Lb : MemLp b 2 P
  LD : MemLp D 2 P
  bit : ∀ ω, J ω = 0 ∨ J ω = 1
  past : IndepFun (fun ω => (h ω, a ω, b ω)) (fun ω => (J ω, D ω)) P
  apart : IndepFun J D P
  ring : (∫ ω, J ω ∂P) = p
  mean : (∫ ω, D ω ∂P) = 0
  square : (∫ ω, D ω ^ 2 ∂P) = q

/-- The height that a ring gives. -/
def ringed (r : ℝ) (h a b : Ω → ℝ) (ω : Ω) : ℝ := max (h ω + r) (max (a ω) (b ω))

/-- The model height after the step. -/
def model (r : ℝ) (h a b J D : Ω → ℝ) (ω : Ω) : ℝ :=
  h ω + D ω + J ω * (ringed r h a b ω - h ω)

variable {h a b J D : Ω → ℝ} {p q : ℝ}

omit [IsProbabilityMeasure P] in
lemma raised_meas (s : StepInput P h a b J D p q) (r : ℝ) : Measurable (ringed r h a b) :=
  (s.mh.add_const r).max (s.ma.max s.mb)

omit [MeasurableSpace Ω] in
lemma raised_abs (r : ℝ) (h a b : Ω → ℝ) (ω : Ω) :
    |ringed r h a b ω| ≤ |h ω| + |a ω| + |b ω| + |r| := by
  have h1 : |ringed r h a b ω| ≤ max |h ω + r| (max |a ω| |b ω|) :=
    abs_max_le_max_abs_abs.trans (max_le_max le_rfl abs_max_le_max_abs_abs)
  refine h1.trans (max_le ?_ (max_le ?_ ?_))
  · linarith [abs_add_le (h ω) r, abs_nonneg (a ω), abs_nonneg (b ω)]
  · linarith [abs_nonneg (h ω), abs_nonneg (b ω), abs_nonneg r]
  · linarith [abs_nonneg (h ω), abs_nonneg (a ω), abs_nonneg r]

lemma raised_square (s : StepInput P h a b J D p q) (r : ℝ) : MemLp (ringed r h a b) 2 P := by
  have h1 : MemLp (fun ω => |h ω| + |a ω| + |b ω| + |r|) 2 P :=
    ((s.Lh.abs.add s.La.abs).add s.Lb.abs).add (memLp_const _)
  refine h1.mono (raised_meas s r).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (raised_abs r h a b ω).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- The mean of a product of a past and a future variable. -/
lemma StepInput.split (s : StepInput P h a b J D p q) {φ : ℝ × ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (iφ : Integrable (fun ω => φ (h ω, a ω, b ω)) P) (iψ : Integrable (fun ω => ψ (J ω, D ω)) P) :
    Integrable (fun ω => φ (h ω, a ω, b ω) * ψ (J ω, D ω)) P ∧
      (∫ ω, φ (h ω, a ω, b ω) * ψ (J ω, D ω) ∂P) =
        (∫ ω, φ (h ω, a ω, b ω) ∂P) * ∫ ω, ψ (J ω, D ω) ∂P := by
  have hi := s.past.comp hφ hψ
  exact ⟨hi.integrable_mul iφ iψ,
    hi.integral_fun_mul_eq_mul_integral iφ.aestronglyMeasurable iψ.aestronglyMeasurable⟩

lemma StepInput.J_int (s : StepInput P h a b J D p q) : Integrable J P := by
  refine Integrable.of_bound s.mJ.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rcases s.bit ω with h | h <;> simp [h]

lemma StepInput.JD (s : StepInput P h a b J D p q) :
    Integrable (fun ω => J ω * D ω) P ∧ (∫ ω, J ω * D ω ∂P) = 0 := by
  have hD : Integrable D P := s.LD.integrable one_le_two
  refine ⟨s.apart.integrable_mul s.J_int hD, ?_⟩
  rw [s.apart.integral_fun_mul_eq_mul_integral s.mJ.aestronglyMeasurable
    s.mD.aestronglyMeasurable, s.mean, mul_zero]

/-- The square of the model about any centre c. -/
theorem model_square (s : StepInput P h a b J D p q) (r c : ℝ) :
    Integrable (fun ω => (model r h a b J D ω - c) ^ 2) P ∧
    (∫ ω, (model r h a b J D ω - c) ^ 2 ∂P) = (∫ ω, (h ω - c) ^ 2 ∂P) + q +
      p * ∫ ω, ((ringed r h a b ω - c) ^ 2 - (h ω - c) ^ 2) ∂P := by
  have LM := raised_square s r
  have i1 : Integrable (fun ω => (h ω - c) ^ 2) P := (s.Lh.sub (memLp_const c)).integrable_sq
  have i2 : Integrable (fun ω => D ω ^ 2) P := s.LD.integrable_sq
  have i3 : Integrable (fun ω => (ringed r h a b ω - c) ^ 2 - (h ω - c) ^ 2) P :=
    (LM.sub (memLp_const c)).integrable_sq.sub i1
  have iD : Integrable D P := s.LD.integrable one_le_two
  have ih : Integrable (fun ω => 2 * (h ω - c)) P :=
    ((s.Lh.sub (memLp_const c)).integrable one_le_two).const_mul 2
  have iM : Integrable (fun ω => 2 * (ringed r h a b ω - h ω)) P :=
    ((LM.sub s.Lh).integrable one_le_two).const_mul 2
  obtain ⟨j1, e1⟩ := s.split (φ := fun x => 2 * (x.1 - c)) (ψ := fun y => y.2)
    (by fun_prop) (by fun_prop) ih iD
  obtain ⟨j2, e2⟩ := s.split (φ := fun x => (max (x.1 + r) (max x.2.1 x.2.2) - c) ^ 2 - (x.1 - c) ^ 2)
    (ψ := fun y => y.1) (by fun_prop) (by fun_prop) i3 s.J_int
  obtain ⟨j3, e3⟩ := s.split (φ := fun x => 2 * (max (x.1 + r) (max x.2.1 x.2.2) - x.1))
    (ψ := fun y => y.1 * y.2) (by fun_prop) (by fun_prop) iM s.JD.1
  rw [s.mean, mul_zero] at e1
  rw [s.ring] at e2
  rw [s.JD.2, mul_zero] at e3
  have key : (fun ω => (model r h a b J D ω - c) ^ 2) = fun ω =>
      (h ω - c) ^ 2 + D ω ^ 2 + 2 * (h ω - c) * D ω +
        ((ringed r h a b ω - c) ^ 2 - (h ω - c) ^ 2) * J ω +
        2 * (ringed r h a b ω - h ω) * (J ω * D ω) := by
    funext ω
    unfold model
    rcases s.bit ω with h | h <;> rw [h] <;> ring
  rw [key]
  refine ⟨(((i1.add i2).add j1).add j2).add j3, ?_⟩
  have t := integral_add' (((i1.add i2).add j1).add j2) j3
  rw [integral_add' ((i1.add i2).add j1) j2, integral_add' (i1.add i2) j1,
    integral_add' i1 i2] at t
  rw [e1, e2, e3, s.square] at t
  refine Eq.trans ?_ (t.trans ?_)
  · rfl
  · change _ + q + 0 + (∫ ω, ((ringed r h a b ω - c) ^ 2 - (h ω - c) ^ 2) ∂P) * p + 0 = _
    ring

/-- The mean of the model. -/
theorem model_mean (s : StepInput P h a b J D p q) (r : ℝ) :
    Integrable (model r h a b J D) P ∧ (∫ ω, model r h a b J D ω ∂P) =
      (∫ ω, h ω ∂P) + p * ∫ ω, (ringed r h a b ω - h ω) ∂P := by
  have ih : Integrable h P := s.Lh.integrable one_le_two
  have iD : Integrable D P := s.LD.integrable one_le_two
  have iM : Integrable (fun ω => ringed r h a b ω - h ω) P :=
    ((raised_square s r).sub s.Lh).integrable one_le_two
  obtain ⟨j, e⟩ := s.split (φ := fun x => max (x.1 + r) (max x.2.1 x.2.2) - x.1)
    (ψ := fun y => y.1) (by fun_prop) (by fun_prop) iM s.J_int
  rw [s.ring] at e
  have key : model r h a b J D = fun ω => h ω + D ω + (ringed r h a b ω - h ω) * J ω := by
    funext ω; unfold model; ring
  rw [key]
  refine ⟨(ih.add iD).add j, ?_⟩
  have t := integral_add' (ih.add iD) j
  rw [integral_add' ih iD] at t
  rw [e, s.mean] at t
  refine Eq.trans ?_ (t.trans ?_)
  · rfl
  · change _ + 0 + (∫ ω, (ringed r h a b ω - h ω) ∂P) * p = _
    ring

end TetrominoDeposition.Mix
