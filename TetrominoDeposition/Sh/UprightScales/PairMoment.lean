/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Two exponential moments for a directed
choice. Book, Chapter 20. Adapted from Sh/Scales/PairMoment.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairGlue

public import TetrominoDeposition.Ages.ChoiceExpCentre

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

variable {θ μ : ℝ}

/-- Taylor bound with an explicitly negative first-order term.
The remainder and the integration lemma are from Ages.ChoiceExpCentre. -/
lemma drift_exp {f : Ω → ℝ} (hf : Integrable f P) (hm : (∫ ω, f ω ∂P) ≤ -c)
    (hc : 0 < c) (ht : 0 ≤ θ) (hu : θ ≤ c/4) (hu' : θ * choiceExpConstant c C 2 ≤ c/2)
    (hb : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < |f ω|} ≤ C * Real.exp (-c*z)) :
    Integrable (fun ω => Real.exp (θ*f ω)) P ∧
    (∫ ω, Real.exp (θ*f ω) ∂P) ≤ Real.exp (-(θ*c/2)) := by
  obtain ⟨hi,he⟩ := choice_exp_moment hf.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc ht hu hb 2
  let g (ω : Ω) := |f ω|^2 * Real.exp (θ*|f ω|)
  let Y (ω : Ω) := 1+θ*f ω+θ^2*g ω
  have h₀ : Integrable (fun ω => 1+θ*f ω) P := (integrable_const _).add (hf.const_mul θ)
  have hY : Integrable Y P := h₀.add (hi.const_mul _)
  have hle (ω : Ω) : Real.exp (θ*f ω) ≤ Y ω := by
    unfold Y g
    simpa only [abs_mul,abs_of_nonneg ht,mul_pow,sq_abs,mul_assoc] using
      choice_exp_remainder (θ*f ω)
  have hI : Integrable (fun ω => Real.exp (θ*f ω)) P := by
    refine hY.mono' (hf.aemeasurable.const_mul θ).exp.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  refine ⟨hI,(integral_mono hI hY hle).trans ?_⟩
  unfold Y g
  rw [integral_add h₀ (hi.const_mul _),integral_add (integrable_const _) (hf.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg θ),
    mul_le_mul_of_nonneg_left hm ht,mul_le_mul_of_nonneg_left hu' ht,
    Real.add_one_le_exp (-(θ*c/2))]

def mark (N : Ω → Counts) (r : Time) (Z : Ω → ℤ) (ω : Ω) := entry (field N ω) r (Z ω)

lemma mark_m (I : AnchorLayer.{u}) (H : Clocks P N) {Z : Ω → ℤ} (hZ : Measurable Z) :
    AEMeasurable (mark N r Z) P := by
  have he : Measurable (fun x : AnchorField × ℤ => entry x.1 r x.2) :=
    measurable_from_prod_countable_left fun i => by simp only [entry]; fun_prop
  exact he.comp_aemeasurable (((fields I H).2.1 0).aemeasurable_snd.prodMk hZ.aemeasurable)

def Step (P : Measure Ω) (N : Ω → Counts) (r : Time) (v D w σ θ c B : ℝ) : Prop :=
  ∃ Z : Ω → ℤ,
    (∀ᵐ ω ∂P, 0 ≤ mark N r Z ω) ∧
    Integrable (fun ω => Real.exp (θ*(-σ*(Z ω:ℝ)/w))) P ∧
    (∫ ω, Real.exp (θ*(-σ*(Z ω:ℝ)/w)) ∂P) ≤ Real.exp (-(θ*c/2)) ∧
    Integrable (fun ω => Real.exp (θ*((r*v - mark N r Z ω)/D))) P ∧
    (∫ ω, Real.exp (θ*((r*v - mark N r Z ω)/D)) ∂P) ≤ Real.exp B

lemma step_of_choice (I : AnchorLayer.{u}) (H : Clocks P N) (hσ : |σ| = 1)
    (hc : 0 < c) (ht : 0 < θ) (hu : θ ≤ c/4)
    (hu' : θ * choiceExpConstant c C 2 ≤ c/2)
    (hw : 0 < w) (hd : 0 < D) (h : Choice.{u} v r D w C c σ) :
    Step P N r v D w σ θ c (choiceExpConstant c C 0) := by
  obtain ⟨f,hf,hf'⟩ := h
  let Z := fun ω => f (fun i t => N ω i (min t r))
  have hZ : Measurable Z := hf.comp (Measurable.of_eval fun i =>
    Measurable.of_eval fun t =>
    (measurable_pi_apply (min t r)).comp ((measurable_pi_apply i).comp H.1))
  obtain ⟨hi,hfinite,hm,hp⟩ := hf' Ω P N H
  have he : ∀ᵐ ω ∂P, 0 ≤ mark N r Z ω ∧
      best (3/4) (N ω) full 0 r (Z ω) 0 = ↑(mark N r Z ω) := by
    filter_upwards [(fields I H).1,hfinite] with ω hn hx using entry_best hn hx
  have him : Integrable (fun ω => -σ*(Z ω:ℝ)/w) P := (hi.const_mul (-σ)).div_const _
  have hmn : (∫ ω, -σ*(Z ω:ℝ)/w ∂P) ≤ -c := by
    rw [integral_div,integral_const_mul,div_le_iff₀ hw,neg_mul,neg_mul]
    exact neg_le_neg hm
  have hz : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < |-σ*(Z ω:ℝ)/w|} ≤ C * Real.exp (-c*z) := by
    intro z hz
    rw [neg_mul]
    refine le_trans (measureReal_mono ?_) (hp z hz)
    intro ω hω
    change z < |-σ*(Z ω:ℝ)/w| at hω
    rw [abs_div,abs_mul,abs_neg,hσ,one_mul,abs_of_pos hw,lt_div_iff₀ hw] at hω
    exact .inl hω
  obtain ⟨h₁,h₂⟩ := drift_exp him hmn hc ht.le hu hu' hz
  refine ⟨Z,he.mono fun _ hω => hω.1,h₁,h₂,?_⟩
  let g (ω : Ω) := ((r:ℝ)*v - mark N r Z ω)/D
  have hg : AEMeasurable g P :=
    (aemeasurable_const.sub (mark_m I H hZ)).div_const _
  have hp' (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z < max (g ω) 0} ≤ C * Real.exp (-c*z) := by
    rw [neg_mul]
    refine le_trans (mono_ae ?_) (hp z hz)
    filter_upwards [he] with ω hω ha
    have h' := (lt_div_iff₀ hd).mp ((lt_max_iff.mp ha).resolve_right
      (not_lt_of_ge (zero_le_one.trans hz)))
    right
    change best (3/4) (N ω) full 0 r (Z ω) 0 < _
    rw [hω.2,WithBot.coe_lt_coe]
    linarith only [h']
  obtain ⟨hj,hb⟩ := choice_exp_moment (hg.max aemeasurable_const)
    (Eventually.of_forall fun _ => le_max_right _ _) hc ht.le hu hp' 0
  simp only [pow_zero,one_mul] at hj hb
  have he' (ω : Ω) : Real.exp (θ*g ω) ≤ Real.exp (θ*max (g ω) 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
  have hk : Integrable (fun ω => Real.exp (θ*g ω)) P :=
    hj.mono' (hg.const_mul θ).exp.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact he' ω)
  exact ⟨hk,(integral_mono hk hj he').trans
    (hb.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)))⟩

end TetrominoDeposition.Sh.UprightScales.Compare
