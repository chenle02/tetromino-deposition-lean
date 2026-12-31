/-
Le Chen. General jars. Adapted from Cell.BondTrial, BondDrift, AgeAverage and BondsClosure.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentTarget
public import TetrominoDeposition.Cell.BondsClosure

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

variable {g : Mark}

def jarAttempt (g : Mark) (N : Ω → Counts) (M : Ω → Marks) (t : Time) : Set Ω :=
  (resumeAt t ∘ recordOf N M) ⁻¹' trial 0 g

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma jar_attempt_meas (h : Inputs μ P N M) (t : Time) : MeasurableSet (jarAttempt g N M t) :=
  (trial_meas _ _).preimage ((resume_meas t).comp (record_meas h))

omit [IsProbabilityMeasure μ] in
lemma jar_attempt_mass (g : Mark) (h : Inputs μ P N M) (t : Time) :
    P.real (jarAttempt g N M t) = Real.exp (-1) * μ.real {g} := by
  have e : recordOf N M ⁻¹' trial 0 g =
      (atCut 1 ∘ recordOf N M) ⁻¹' trial 0 g :=
    Set.ext fun ω => (trial_stop _ _ _).symm
  rw [jarAttempt,fresh_mass h _ _ (trial_meas _ _),e,trial_mass h,trialProb]

lemma jar_attempt_indep (h : Inputs μ P N M) (t : Time) :
    IndepFun ((jarAttempt g N M t).indicator fun _ => (1:ℝ))
      (fun ω => bond (sampleScores N M ω) (initialWindow t) 0 0) P := by
  let F := (trial 0 g).indicator fun _ => (1:ℝ)
  have hf : Measurable F := measurable_const.indicator (trial_meas _ _)
  have hi := (split_records h t).1.symm.comp (hf.comp measurable_fst)
    ((bond_meas (initialWindow t) 0 0).comp measurable_snd)
  have e : (F ∘ Prod.fst) ∘ nextRecord t ∘ sampleRecord N M =
      ((jarAttempt g N M t).indicator fun _ => (1:ℝ)) := by
    funext ω
    by_cases hω : ω ∈ jarAttempt g N M t
    · exact (indicator_of_mem (show resumeAt t (N ω,M ω) ∈ trial 0 g from hω)
        (fun _ => (1:ℝ))).trans (indicator_of_mem hω (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem (show resumeAt t (N ω,M ω) ∉ trial 0 g from hω)
        (fun _ => (1:ℝ))).trans (indicator_of_notMem hω _).symm
  rw [e] at hi
  simpa only [comp_def,pastRecord,sampleRecord,bond,past_score,sampleScores] using hi

lemma jar_attempt_step {t : Time} (hg₀ : interacting g) {n : Counts} {m : Marks} (hn : good n)
    (ha : resumeAt t (n,m) ∈ trial 0 g) :
    0 ≤ passage n m t (t+1) 1 0 := by
  have hg := (resume_routes hn t m).1
  have hp := first_offer (x:=1) (y:=0) hg ha.1 ha.2 (by simpa using (catalogue_moves g hg₀).1)
  apply (probe_shift_time hn m t 1 1 0).mp
  rw [probe_iff hg]
  obtain ⟨q,e,cs,hq⟩ := optimal_weight hg (show (0:Time) ≤ 1 from bot_le)
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℤ)).trans_le hp))
  rw [e,← WithBot.coe_zero,WithBot.coe_le_coe] at hp
  exact ⟨q,⟨cs,hq⟩,hp⟩

lemma jar_bond_drift (h : Inputs μ P N M) (hg₀ : interacting g) (t : Time) :
    Real.exp (-1) * μ.real {g} * sigma P N M t ≤
    2 * (plainMean P N M (t+1) - plainMean P N M t) := by
  let D := fun ω => bond (sampleScores N M ω) (initialWindow t) 0 0
  let S := scoreFromZero N M .output 0 0
  let F := (jarAttempt g N M t).indicator fun _ => (1:ℝ)
  let Y := fun ω => |D ω| + D ω
  have hi : Integrable D P := bond_int h _ _ _
  have hj : Integrable Y P := hi.abs.add hi
  have hf : Integrable F P := (integrable_const _).indicator (jar_attempt_meas (g:=g) h t)
  have ind : IndepFun F Y P := (jar_attempt_indep (g:=g) h t).comp measurable_id
    (show Measurable (fun d : ℝ => |d|+d) from continuous_abs.measurable.add measurable_id)
  have ef : (∫ ω, F ω ∂P) = Real.exp (-1) * μ.real {g} := by
    unfold F
    rw [integral_indicator (jar_attempt_meas (g:=g) h t),setIntegral_const,
      smul_eq_mul,mul_one,jar_attempt_mass g h t]
  have ey : (∫ ω, Y ω ∂P) = sigma P N M t := by
    unfold Y
    rw [integral_add hi.abs hi,show (∫ ω, D ω ∂P) = 0 from bond_mean h _ _ _,add_zero]
    rfl
  have hs (r) : Integrable (S r) P := fromZero_int h _ _ _ _
  have hj' : Integrable (fun ω => S (t+1) ω - S t ω) P := (hs _).sub (hs _)
  rw [← ef,← ey,← ind.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    hj.aestronglyMeasurable]
  change _ ≤ 2 * ((∫ ω, S (t+1) ω ∂P) - ∫ ω, S t ω ∂P)
  rw [← integral_sub (hs _) (hs _),← integral_const_mul]
  refine integral_mono_ae (ind.integrable_mul hf hj) (hj'.const_mul _) ?_
  filter_upwards [search_event h.1] with ω hw
  have base : S t ω ≤ S (t+1) ω :=
    score_time_mono hw.1 hw.2 (M ω) .output 0 0 le_self_add
  by_cases hx : ω ∈ jarAttempt g N M t
  · have gain := join_connection (side:=.output) (u:=0) (z:=1) (s:=1) (t:=t)
      hw.1 hw.2 (jar_attempt_step (t:=t) hg₀ hw.1 hx)
    have hd : D ω ≤ S (t+1) ω - S t ω := by
      simp only [scoringStart,later_zero,zero_mul,add_zero] at gain
      simp only [D,S,bond,sampleScores,scores,scoreFromZero,zero_add,add_zero] at gain ⊢
      exact sub_le_sub gain le_rfl
    unfold F Y
    rw [indicator_of_mem hx,one_mul]
    rcases le_total 0 (D ω) with hp|hn
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_nonpos hn]; linarith
  · unfold F
    rw [indicator_of_notMem hx,zero_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr base)

lemma jar_age_sum (h : Inputs μ P N M) (hg₀ : interacting g) (t : Time) (k : ℕ) :
    let m := plainMean P N M
    k * (Real.exp (-1) * μ.real {g} * sigma P N M t) ≤
      2 * (m (k+t) - m t + m k - m 0) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (abs_le.mp (sigma_diff h k t)).1
    have hpos := mul_le_mul_of_nonneg_left he
      (show 0 ≤ Real.exp (-1) * μ.real {g} from mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    rw [Nat.cast_succ,Nat.cast_succ,add_right_comm (k:Time) 1 t]
    linarith [jar_bond_drift h hg₀ (k+t),jar_bond_drift h hg₀ k]

lemma jar_sigma_bound (h : Inputs μ P N M) (hg₀ : interacting g) (hα : 0 < μ.real {g}) (t : Time) :
    sigma P N M t ≤ (384 * Real.exp 1 ^ 2 / μ.real {g}) := by
  have he := Real.exp_pos 1
  have hb : Real.exp (-1) * μ.real {g} * sigma P N M t ≤ 384 * Real.exp 1 := by
    by_contra! hx
    obtain ⟨k,hk⟩ := exists_nat_gt (192 * Real.exp 1 * t /
      (Real.exp (-1) * μ.real {g} * sigma P N M t - 384 * Real.exp 1))
    have hg := (div_lt_iff₀ (sub_pos.mpr hx)).mp hk
    have h₁ := (plain_bounds h (k+t)).2
    have h₂ := (plain_bounds h k).2
    rw [NNReal.coe_add,NNReal.coe_natCast] at h₁
    rw [NNReal.coe_natCast] at h₂
    linarith only [hg,h₁,h₂,(plain_bounds h t).1,(plain_bounds h 0).1,jar_age_sum h hg₀ t k]
  rw [Real.exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,(div_le_iff₀ he)] at hb
  rw [le_div_iff₀ hα]
  linarith

lemma jar_bond_cost (h : Inputs μ P N M) (hg₀ : interacting g) (hα : 0 < μ.real {g}) (t : Time)
    (z : ℤ) (u : ℝ) :
    (∫ ω, |bond (sampleScores N M ω) (initialWindow t) u z| ∂P) ≤ (384 * Real.exp 1 ^ 2 / μ.real {g}) + |u| := by
  let D := fun v ω => bond (sampleScores N M ω) (initialWindow t) v z
  have hi (v) : Integrable (D v) P := bond_int h _ _ _
  have hj : Integrable (fun ω => |D u ω - D 0 ω|) P := ((hi u).sub (hi 0)).abs
  have ho : (∫ ω, |D 0 ω| ∂P) ≤ (384 * Real.exp 1 ^ 2 / μ.real {g}) :=
    (old_mean h t z).trans_le (jar_sigma_bound h hg₀ hα t)
  calc
    _ ≤ ∫ ω, |D 0 ω| + |D u ω - D 0 ω| ∂P := by
      refine integral_mono (hi u).abs ((hi 0).abs.add hj) fun ω => ?_
      simpa only [add_sub_cancel,add_sub_cancel_left] using abs_add_le (D 0 ω) (D u ω - D 0 ω)
    _ ≤ _ := by
      rw [integral_add (hi 0).abs hj]
      exact add_le_add ho (tilt_cost h t z u).le

end TetrominoDeposition.Sh.Speed
