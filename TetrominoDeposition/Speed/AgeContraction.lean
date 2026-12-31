/-
Le Chen. Clause (b2) of StationaryGradients: the age distance cannot increase when both ages
grow by the same time on common clocks. The two ages t and T, ending at t, are two profiles at
the cut τ = physical t. After τ both evolve on the resumed clocks, which are independent of
the pair and have the original law. The pair's gradients are read from the score field, so the
pair is jointly stationary, and `flow_contraction` applies. (M2).
-/
module

public import TetrominoDeposition.Speed.AgeRestart
public import TetrominoDeposition.Speed.GradientContraction
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Speed.StationaryGradientsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The two profiles at the cut τ, read from the stopped clocks: the straight
start of slope u/d run from 0 and from σ. -/
def cutPairOf (u : ℝ) (σ τ : Time) (c : Counts × Marks) : Pair :=
  (fun x => flowRead 0 τ x (c, fun y : ℤ => u / X.d * y),
    fun x => flowRead σ τ x (c, fun y : ℤ => u / X.d * y))

lemma cutPairOf_measurable (u : ℝ) (σ τ : Time) : Measurable (cutPairOf X u σ τ) :=
  (Measurable.of_eval fun x => (flowRead_measurable 0 τ x).comp
      (measurable_id.prodMk measurable_const)).prodMk
    (Measurable.of_eval fun x => (flowRead_measurable σ τ x).comp
      (measurable_id.prodMk measurable_const))

lemma cutPairOf_atCut (u : ℝ) (σ τ : Time) (n : Counts) (b : Marks) :
    cutPairOf X u σ τ (atCut τ (n,b)) =
      (flow realStep n b 0 (fun y : ℤ => u / X.d * y) τ,
        flow realStep n b σ (fun y : ℤ => u / X.d * y) τ) :=
  Prod.ext (funext fun x => (flow_read 0 τ x n b _).symm)
    (funext fun x => (flow_read σ τ x n b _).symm)

lemma physical_zero : X.physical 0 = 0 := by
  simp [Diagram.physical]

lemma slab_zero_start (p : ℝ) : (X.slab 0 p).val.1 = 0 := by
  rw [X.slab_start, physical_zero]

/-- The pair at the cut with the resumed clocks. -/
def cutInput (u t T : ℝ) (ω : Ω) : Pair × (Counts × Marks) :=
  (cutPairOf X u (X.physical (t-T)) (X.physical t)
      (atCut (X.physical t) (recordOf X.N (marks ∘ X.B) ω)),
    resumeAt (X.physical t) (recordOf X.N (marks ∘ X.B) ω))

lemma cutInput_measurable (u t T : ℝ) : Measurable (cutInput X u t T) :=
  ((cutPairOf_measurable X _ _ _).comp ((atCut_meas _).comp (record_measurable X))).prodMk
    ((resume_meas _).comp (record_measurable X))

/-- The pathwise split at the cut: the gradient difference of the grown ages is
d times the bond difference of the pair at the cut, evolved on the resumed clocks. -/
lemma age_split {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u : ℝ)
    {t T s : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) (hs : 0 ≤ s) :
    |X.gradient 0 (t+s) u 0 ω - X.gradient (t-T) (T+s) u 0 ω| =
      X.d * pairBond (X.physical s) 0 (cutInput X u t T ω) := by
  unfold cutInput
  have ht : 0 ≤ t := hT.trans hTt
  have htT : 0 ≤ t - T := sub_nonneg.mpr hTt
  have e2 : (X.slab 0 (t+s)).val.2 = X.physical t + X.physical s := by
    rw [X.slab_finish le_rfl (add_nonneg ht hs), zero_add, X.physical_add ht hs]
  have e3 : (X.slab (t-T) (T+s)).val.1 = X.physical (t-T) := X.slab_start _ _
  have e4 : (X.slab (t-T) (T+s)).val.2 = X.physical t + X.physical s := by
    rw [X.slab_finish htT (add_nonneg hT hs), show t - T + (T+s) = t + s by ring,
      X.physical_add ht hs]
  have hστ : X.physical (t-T) ≤ X.physical t := physical_mono (X := X) (by linarith)
  have hres (h : Profile ℝ) :
      flow realStep (X.N ω) (marks (X.B ω)) (X.physical t) h (X.physical t + X.physical s) =
        flow realStep (resumeAt (X.physical t) (X.N ω, marks (X.B ω))).1
          (resumeAt (X.physical t) (X.N ω, marks (X.B ω))).2 0 h (X.physical s) :=
    funext (flow_resume hn _ _ _ h)
  have hrec : recordOf X.N (marks ∘ X.B) ω = (X.N ω, marks (X.B ω)) := rfl
  rw [gradient_flow X hn hd, gradient_flow X hn hd, slab_zero_start, e2, e3, e4,
    flow_comp reads_real hn _ _ (zero_le : (0:Time) ≤ X.physical t)
      (le_self_add : X.physical t ≤ X.physical t + X.physical s),
    flow_comp reads_real hn _ _ hστ (le_self_add : X.physical t ≤ X.physical t + X.physical s),
    hres, hres, hrec, cutPairOf_atCut]
  have key : ∀ a b c e : ℝ,
      |X.d * (a - b) - X.d * (c - e)| = X.d * |(a - c) - (b - e)| := by
    intro a b c e
    rw [show X.d * (a - b) - X.d * (c - e) = X.d * ((a - c) - (b - e)) by ring, abs_mul,
      abs_of_pos (show 0 < X.d from Real.sqrt_pos.2 X.pos)]
  exact key _ _ _ _

/-- The gradient field of the pair at the cut, read from the score field. -/
def cutField (u t T : ℝ) (S : ScoreField) : ℤ → ℝ × ℝ :=
  fun i => (bond S (X.slab 0 t) (u / X.d) i, bond S (X.slab (t-T) T) (u / X.d) i)

lemma cutField_measurable (u t T : ℝ) : Measurable (cutField X u t T) :=
  Measurable.of_eval fun i => (bond_meas _ _ i).prodMk (bond_meas _ _ i)

lemma cutField_shift (u t T : ℝ) (k : ℤ) (S : ScoreField) :
    shift k (cutField X u t T S) = cutField X u t T (shift k S) := by
  funext i
  have e : i + 1 + k = i + k + 1 := by ring
  simp only [shift, cutField, bond, e]

/-- On good clocks, the gradients of the pair at the cut are the cut field. -/
lemma cut_grad {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u : ℝ)
    {t T : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) :
    gradPair (cutPairOf X u (X.physical (t-T)) (X.physical t)
      (atCut (X.physical t) (recordOf X.N (marks ∘ X.B) ω))) =
      cutField X u t T (scores (X.N ω) (marks (X.B ω))) := by
  have ht : 0 ≤ t := hT.trans hTt
  have htT : 0 ≤ t - T := sub_nonneg.mpr hTt
  have hd0 : X.d ≠ 0 := (Real.sqrt_pos.2 X.pos).ne'
  have hrec : recordOf X.N (marks ∘ X.B) ω = (X.N ω, marks (X.B ω)) := rfl
  have f1 : (X.slab 0 t).val.2 = X.physical t := by
    rw [X.slab_finish le_rfl ht, zero_add]
  have f2 : (X.slab (t-T) T).val.2 = X.physical t := by
    rw [X.slab_finish htT hT, sub_add_cancel]
  funext i
  rw [hrec, cutPairOf_atCut]
  refine Prod.ext ?_ ?_
  · have g := gradient_flow X hn hd 0 t u i
    rw [slab_zero_start, f1] at g
    unfold Diagram.gradient at g
    exact (mul_left_cancel₀ hd0 g).symm
  · have g := gradient_flow X hn hd (t-T) T u i
    rw [X.slab_start, f2] at g
    unfold Diagram.gradient at g
    exact (mul_left_cancel₀ hd0 g).symm

/-- The joint law of the pair at the cut. -/
def cutLaw (u t T : ℝ) : Measure Pair :=
  X.law.map (cutPairOf X u (X.physical (t-T)) (X.physical t) ∘ atCut (X.physical t) ∘
    recordOf X.N (marks ∘ X.B))

lemma cutPair_measurable (u t T : ℝ) :
    Measurable (cutPairOf X u (X.physical (t-T)) (X.physical t) ∘ atCut (X.physical t) ∘
      recordOf X.N (marks ∘ X.B)) :=
  (cutPairOf_measurable X _ _ _).comp ((atCut_meas _).comp (record_measurable X))

lemma cutLaw_prob (u t T : ℝ) : IsProbabilityMeasure (cutLaw X u t T) :=
  (Measure.isProbabilityMeasure_map_iff (cutPair_measurable X u t T).aemeasurable).mpr
    inferInstance

/-- The pair at the cut is jointly stationary. -/
lemma cut_stationary (u : ℝ) {t T : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) :
    JointlyStationary (cutLaw X u t T) := by
  have hP := cutPair_measurable X u t T
  have hd0 : X.d ≠ 0 := (Real.sqrt_pos.2 X.pos).ne'
  have hae : (fun ω => gradPair ((cutPairOf X u (X.physical (t-T)) (X.physical t) ∘
      atCut (X.physical t) ∘ recordOf X.N (marks ∘ X.B)) ω)) =ᵐ[X.law]
      fun ω => cutField X u t T (scores (X.N ω) (marks (X.B ω))) := by
    filter_upwards [search_event X.clocks.1] with ω hω
    exact cut_grad X hω.1 hω.2 u hT hTt
  have hL := (scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1
  have hF := cutField_measurable X u t T
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have hsh : Measurable (fun v : ℤ → ℝ × ℝ => shift k v) :=
      Measurable.of_eval fun x => measurable_pi_apply (x+k)
    have hg' : Measurable (fun p : Pair => shift k (gradPair p)) := hsh.comp gradPair_measurable
    refine ⟨hg'.aemeasurable, ?_⟩
    unfold cutLaw
    rw [Measure.map_map hg' hP, Measure.map_map gradPair_measurable hP]
    have i1 : (fun p => shift k (gradPair p)) ∘ (cutPairOf X u (X.physical (t-T)) (X.physical t) ∘
        atCut (X.physical t) ∘ recordOf X.N (marks ∘ X.B)) =ᵐ[X.law]
        cutField X u t T ∘ (fun ω => shift k (scores (X.N ω) (marks (X.B ω)))) := by
      filter_upwards [hae] with ω hω
      rw [Function.comp_apply, hω, cutField_shift]
      rfl
    have i2 : gradPair ∘ (cutPairOf X u (X.physical (t-T)) (X.physical t) ∘
        atCut (X.physical t) ∘ recordOf X.N (marks ∘ X.B)) =ᵐ[X.law]
        cutField X u t T ∘ (fun ω => scores (X.N ω) (marks (X.B ω))) := hae
    rw [Measure.map_congr i1, Measure.map_congr i2]
    exact ((hL k).comp hF).map_eq
  · have ha : AEStronglyMeasurable (fun p : Pair => grad p.1 0) (cutLaw X u t T) :=
      ((grad_measurable 0).comp measurable_fst).aestronglyMeasurable
    unfold cutLaw at ha ⊢
    rw [integrable_map_measure ha hP.aemeasurable]
    refine ((gradient_integrable X 0 t u 0).div_const X.d).congr ?_
    filter_upwards [hae] with ω hω
    have h0 := congrArg (fun v => (v 0).1) hω
    simp only [gradPair, cutField] at h0
    show X.gradient 0 t u 0 ω / X.d = grad ((cutPairOf X u (X.physical (t-T)) (X.physical t) ∘
      atCut (X.physical t) ∘ recordOf X.N (marks ∘ X.B)) ω).1 0
    rw [h0]
    unfold Diagram.gradient
    field_simp
  · have ha : AEStronglyMeasurable (fun p : Pair => grad p.2 0) (cutLaw X u t T) :=
      ((grad_measurable 0).comp measurable_snd).aestronglyMeasurable
    unfold cutLaw at ha ⊢
    rw [integrable_map_measure ha hP.aemeasurable]
    refine ((gradient_integrable X (t-T) T u 0).div_const X.d).congr ?_
    filter_upwards [hae] with ω hω
    have h0 := congrArg (fun v => (v 0).2) hω
    simp only [gradPair, cutField] at h0
    show X.gradient (t-T) T u 0 ω / X.d = grad ((cutPairOf X u (X.physical (t-T)) (X.physical t) ∘
      atCut (X.physical t) ∘ recordOf X.N (marks ∘ X.B)) ω).2 0
    rw [h0]
    unfold Diagram.gradient
    field_simp

/-- The mean bond difference of the pair at the cut, evolved on the resumed
clocks, in the product form of `flow_contraction`. -/
lemma lintegral_cut (u t T : ℝ) (r : Time) :
    ∫⁻ ω, ENNReal.ofReal (pairBond r 0 (cutInput X u t T ω)) ∂X.law =
      ∫⁻ z, ENNReal.ofReal (evolvedBond X.N X.B r 0 z) ∂((cutLaw X u t T).prod X.law) :=
  lintegral_restart X _ (cutPairOf_measurable X u _ _) (X.physical t)
    (ENNReal.measurable_ofReal.comp (pairBond_measurable r 0))

/-- Clause (b2): the age distance cannot increase when both ages grow. -/
theorem ageContraction.{w} : AgeContraction.{w} := by
  intro Ω _ X u T t s hT hTt hs
  refine ⟨gradient_integrable X _ _ _ _, gradient_integrable X _ _ _ _, ?_⟩
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hm (r : Time) : Measurable (fun ω => pairBond r 0 (cutInput X u t T ω)) :=
    (pairBond_measurable r 0).comp (cutInput_measurable X u t T)
  have dist_eq (s' : ℝ) (hs' : 0 ≤ s') : X.ageDistance u (t+s') (T+s') =
      X.d * ∫ ω, pairBond (X.physical s') 0 (cutInput X u t T ω) ∂X.law := by
    unfold Diagram.ageDistance
    rw [show t + s' - (T + s') = t - T by ring, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [search_event X.clocks.1] with ω hω
    exact age_split X hω.1 hω.2 u hT hTt hs'
  have h0 := dist_eq 0 le_rfl
  simp only [add_zero] at h0
  rw [dist_eq s hs, h0]
  refine mul_le_mul_of_nonneg_left ?_ hd0.le
  have hρ := cut_stationary X u hT hTt
  have := cutLaw_prob X u t T
  have hmono : ∫⁻ ω, ENNReal.ofReal (pairBond (X.physical s) 0 (cutInput X u t T ω)) ∂X.law ≤
      ∫⁻ ω, ENNReal.ofReal (pairBond (X.physical 0) 0 (cutInput X u t T ω)) ∂X.law := by
    rw [lintegral_cut, lintegral_cut]
    exact flow_contraction (ρ := cutLaw X u t T) (P := X.law) X.clocks hρ
      (physical_mono (X := X) hs)
  have hint : Integrable (fun ω => pairBond (X.physical 0) 0 (cutInput X u t T ω)) X.law := by
    have h1 : Integrable (fun ω => X.d⁻¹ *
        |X.gradient 0 t u 0 ω - X.gradient (t-T) T u 0 ω|) X.law :=
      (((gradient_integrable X _ _ _ _).sub (gradient_integrable X _ _ _ _)).abs).const_mul _
    refine h1.congr ?_
    filter_upwards [search_event X.clocks.1] with ω hω
    have e := age_split X hω.1 hω.2 u hT hTt le_rfl
    simp only [add_zero] at e
    rw [e, ← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => pairBond_nonneg _ _ _)
      (hm _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => pairBond_nonneg _ _ _)
      (hm _).aestronglyMeasurable]
  exact ENNReal.toReal_mono hint.lintegral_lt_top.ne hmono

end TetrominoDeposition.Speed
