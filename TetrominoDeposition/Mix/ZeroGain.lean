/-
Le Chen. The mean gain under a local limit at fraction zero is at most t g(v). A height never
falls by more than the noise at its own site: the path that stays has the noise increment as
its reward. So the gain is bounded below by an integrable function of the noise alone, for
every profile. The gain cut at the level M passes to the limit of the averages over the age.
For these the sum over the ages telescopes, and the mean height at age s lies between 0 and s
g(v). Then M goes to infinity by Fatou's lemma. Neither convexity nor `NotInteriorAffine` is
used. Book, Chapter 14, proof of L:power-invariant, the upper bound for the gain.
-/
module

public import TetrominoDeposition.Mix.ZeroInvariance
public import TetrominoDeposition.Mix.ZeroGradient
import TetrominoDeposition.Mix.RedrawRoute
import TetrominoDeposition.Speed.CostMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

/-- The gain at the site i in time t, from the profile z.1 on the inputs z.2. -/
def riseAt (v : ℝ) (t : Time) (i : ℤ) (z : Profile ℝ × (Counts × Noise)) : ℝ :=
  stepAt v t z.1 z.2 i - z.1 i

/-- The size of the noise increment at the site i. -/
def dropAt (t : Time) (i : ℤ) (x : Counts × Noise) : ℝ := |x.2 i t - x.2 i 0|

/-- The value cut at the levels -M and M. -/
def trim (M x : ℝ) : ℝ := max (-M) (min x M)

section Real

lemma trim_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |trim M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

lemma trim_upper {M x d : ℝ} (hx : -d ≤ x) : trim M x ≤ x + max (d - M) 0 := by
  refine max_le ?_ ((min_le_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
  linarith [le_max_left (d - M) 0]

lemma trim_lower {M x d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : -d ≤ x) : -d ≤ trim M x :=
  le_max_of_le_right (le_min hx (by linarith))

lemma trim_continuous (M : ℝ) : Continuous (trim M) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma trim_eq {M x : ℝ} (h : |x| ≤ M) : trim M x = x := by
  rw [trim,min_eq_left (abs_le.1 h).2,max_eq_right (abs_le.1 h).1]

/-- A function between 0 and s G gains at most t (T+t) G when its window moves by t. -/
lemma window_move {m : ℝ → ℝ} {G T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (h0 : ∀ s, 0 ≤ m s)
    (hG : 0 ≤ G) (hm : ∀ s, 0 ≤ s → m s ≤ s * G) (hi : IntegrableOn m (Icc 0 (T+t))) :
    IntegrableOn (fun s => m (s+t)) (Icc 0 T) ∧
      (∫ s in Icc 0 T, m (s+t)) - ∫ s in Icc 0 T, m s ≤ t * ((T+t) * G) := by
  have hI : IntervalIntegrable m volume 0 (T+t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hi
  have part (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T+t) :
      IntervalIntegrable m volume a b :=
    hI.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ha (hab.trans hb))
      (mem_uIcc_of_le (ha.trans hab) hb))
  have moved : IntervalIntegrable (fun s => m (s+t)) volume 0 T := by
    have := (part t (T+t) ht (by linarith) le_rfl).comp_add_right t
    simpa using this
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 moved,?_⟩
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_right (fun s => m s) t,zero_add]
  have e₁ := intervalIntegral.integral_add_adjacent_intervals
    (part 0 t le_rfl ht (by linarith)) (part t (T+t) ht (by linarith) le_rfl)
  have e₂ := intervalIntegral.integral_add_adjacent_intervals
    (part 0 T le_rfl hT (by linarith)) (part T (T+t) hT (by linarith) le_rfl)
  have low : 0 ≤ ∫ s in (0:ℝ)..t, m s := intervalIntegral.integral_nonneg ht fun s _ => h0 s
  have up : ∫ s in T..(T+t), m s ≤ t * ((T+t) * G) := by
    calc _ ≤ ∫ _ in T..(T+t), (T+t) * G :=
          intervalIntegral.integral_mono_on (by linarith) (part T (T+t) hT (by linarith) le_rfl)
            intervalIntegrable_const fun s hs =>
              (hm s (hT.trans hs.1)).trans (mul_le_mul_of_nonneg_right hs.2 hG)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  linarith

end Real

section Path

variable {n : Counts} {w : Noise}

/-- A path that only stays has the noise increment as its reward, for continuous noise. -/
lemma still_reward {a T : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ}
    (h : NoiseRoute 0 n w a e T x c y q) (hw : ∀ i, Continuous (w i)) (hc : ∀ i ∈ c, i = 0) :
    y = x ∧ q = w x T - w x a := by
  have top (e : Bool) (x : ℤ) (T : Time) : topValue e (w x) T = w x T := by
    cases e
    · rw [top_open]
      exact (hw x).continuousWithinAt.leftLim_eq
    · rfl
  induction h with
  | stop _ => exact ⟨rfl,by rw [top]⟩
  | step hu hit last hi tail ih =>
    obtain rfl := hc _ (List.mem_cons_self ..)
    obtain ⟨h₁,h₂⟩ := ih fun i hi => hc i (List.mem_cons_of_mem _ hi)
    rw [add_zero] at h₁ h₂
    refine ⟨h₁,?_⟩
    rw [top,h₂]
    simp

/-- A height falls by at most the noise at its site. -/
lemma reader_low (h : Regular n w) (hw : ∀ i, Continuous (w i)) (f : Profile ℝ) (t : Time)
    (x : ℤ) : f x + (w x t - w x 0) ≤ reader (n,w,f) x t := by
  obtain ⟨m,q,r⟩ := stay_path h.1.1 w 0 x true t
  obtain ⟨-,rfl⟩ := still_reward r hw fun i hi => List.eq_of_mem_replicate hi
  exact (reader_top h f t x).2 ⟨(List.replicate m 0,x,w x t - w x 0),r,rfl⟩

lemma rise_low (h : Regular n w) (hw : ∀ i, Continuous (w i)) (v : ℝ) (t : Time) (i : ℤ)
    (p : Profile ℝ) : w i t - w i 0 ≤ riseAt v t i (p,(n,w)) := by
  have := reader_low h hw (fun j => p j + v * j) t i
  simp only [riseAt, stepAt]
  linarith

lemma rise_drop (h : Regular n w) (hw : ∀ i, Continuous (w i)) (v : ℝ) (t : Time) (i : ℤ)
    (p : Profile ℝ) : -dropAt t i (n,w) ≤ riseAt v t i (p,(n,w)) :=
  (neg_abs_le _).trans (rise_low h hw v t i p)

/-- The gain after s from the line is a difference of two heights. -/
lemma rise_restart (h : Regular n w) (v : ℝ) (s t : Time) (i : ℤ) :
    riseAt v t i (lineAt v s (n,w),later s (n,w)) =
      stepAt v (s+t) 0 (n,w) i - stepAt v s 0 (n,w) i := by
  have e : (fun j : ℤ => repin (stepAt v s 0 (n,w)) j + v * j) = fun j : ℤ =>
      reader (n,w,fun j => (0 : Profile ℝ) j + v * j) j s + -stepAt v s 0 (n,w) 0 := by
    funext j
    simp only [repin, stepAt]
    ring
  have c := reader_const (h.later s) (fun j => reader (n,w,fun j => (0 : Profile ℝ) j + v * j) j s)
    (-stepAt v s 0 (n,w) 0) i t
  rw [← reader_restart h] at c
  rw [riseAt,lineAt_step h]
  change reader ((later s (n,w)).1,(later s (n,w)).2,
    fun j : ℤ => repin (stepAt v s 0 (n,w)) j + v * j) i t - v * i -
      repin (stepAt v s 0 (n,w)) i = _
  rw [e,c]
  simp only [repin, stepAt]
  ring

lemma rise_continuous (h : Regular n w) (v : ℝ) (t : Time) (i : ℤ) :
    Continuous fun p : Profile ℝ => riseAt v t i (p,(n,w)) :=
  ((continuous_apply i).comp (stepAt_continuous h v t)).sub (continuous_apply i)

lemma rise_measurable (v : ℝ) (t : Time) (i : ℤ) : Measurable (riseAt v t i) :=
  ((measurable_pi_apply i).comp (stepAt_measurable v t)).sub
    ((measurable_pi_apply i).comp measurable_fst)

lemma drop_measurable (t : Time) (i : ℤ) : Measurable (dropAt t i) :=
  continuous_abs.measurable.comp ((noise_read i t).sub (noise_read i 0))

end Path

section Mean

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
lemma noise_continuous (h : BrownianClocks P N W) : ∀ᵐ ω ∂P, ∀ i, Continuous (W ω i) :=
  ae_all_iff.2 fun i => (h.2.2.2.2 i).cont

omit [IsProbabilityMeasure P] in
lemma noise_mean (h : BrownianClocks P N W) (t : Time) (i : ℤ) :
    Integrable (fun ω => W ω i t - W ω i 0) P ∧ ∫ ω, (W ω i t - W ω i 0) ∂P = 0 := by
  have b := (h.2.2.2.2 i).toIsPreBrownianReal
  have m (s : Time) : ∫ ω, W ω i s ∂P = 0 := b.integral_eval s
  refine ⟨(b.integrable_eval t).sub (b.integrable_eval 0),?_⟩
  rw [integral_sub (b.integrable_eval t) (b.integrable_eval 0),m t,m 0,sub_zero]

omit [IsProbabilityMeasure P] in
lemma drop_integrable (h : BrownianClocks P N W) (t : Time) (i : ℤ) :
    Integrable (fun ω => dropAt t i (N ω,W ω)) P := (noise_mean h t i).1.abs

/-- The mean height at the site i, from the line, with the slope removed. -/
def heightMean (P : Measure S) (N : S → Counts) (W : S → Noise) (v : ℝ) (i : ℤ) (s : ℝ) : ℝ :=
  ∫ ω, evolveAt (N ω) (W ω) v s 0 i ∂P

lemma heightMean_nonneg (h : BrownianClocks P N W) (v : ℝ) (i : ℤ) (s : ℝ) :
    0 ≤ heightMean P N W v i s := by
  rw [← (noise_mean h s.toNNReal i).2]
  refine integral_mono_ae (noise_mean h s.toNNReal i).1 (line_integrable h v s i) ?_
  filter_upwards [regular_clocks h,noise_continuous h] with ω hω hw
  rw [evolveAt_step hω]
  have := rise_low hω hw v s.toNNReal i 0
  simpa only [riseAt, Pi.zero_apply, sub_zero] using this

/-- The mean height at age s is at most s g(v), at every site. -/
lemma heightMean_le (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (v : ℝ) (i : ℤ) {s : ℝ}
    (hs : 0 ≤ s) : heightMean P N W v i s ≤ s * g v := by
  obtain ⟨C,-,use⟩ := mean_bias |v| (abs_nonneg v)
  have b := (use 0 g hg v le_rfl).1 s.toNNReal
  have h' := clocks_shift h i
  rw [← Frac.mean_eq (Frac.brownian_mix h') v s.toNNReal,Real.coe_toNNReal s hs] at b
  refine le_trans (le_of_eq (integral_congr_ae ?_)) b
  filter_upwards [regular_clocks h,line_value_ae h' v s 0] with ω hω e
  rw [← e,evolveAt_step hω,evolveAt_step (hω.shift i)]
  have c := reader_const (hω.shift i) (Graphical.shift i fun j : ℤ =>
    (0 : Profile ℝ) j + v * j) (-(v * i)) 0 s.toNNReal
  rw [reader_shift hω] at c
  have a : (fun j : ℤ => Graphical.shift i (fun j : ℤ => (0 : Profile ℝ) j + v * j) j +
      -(v * i)) = fun j : ℤ => (0 : Profile ℝ) j + v * j := by
    funext j
    simp only [Graphical.shift, Pi.zero_apply]
    push_cast
    ring
  rw [a,zero_add] at c
  simp only [stepAt]
  rw [c]
  push_cast
  ring

lemma heightMean_integrable (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (v : ℝ) (i : ℤ)
    (T : ℝ) : IntegrableOn (heightMean P N W v i) (Icc 0 T) := by
  have j : AEMeasurable (fun z : ℝ × S => evolveAt (N z.2) (W z.2) v z.1 0 i)
      ((volume.restrict (Icc 0 T)).prod P) :=
    (evolve_joint (h.1.1.comp measurable_snd) (h.2.1.comp measurable_snd) measurable_const
      measurable_fst (Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)) i).sub_const _
  have m : AEStronglyMeasurable (heightMean P N W v i) (volume.restrict (Icc 0 T)) :=
    j.aestronglyMeasurable.integral_prod_right'
  have g0 : 0 ≤ g v := by
    have := (heightMean_nonneg h v i 1).trans (heightMean_le h hg v i zero_le_one)
    linarith
  refine Integrable.of_bound m (T * g v) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (heightMean_nonneg h v i s)]
  exact (heightMean_le h hg v i hs.1).trans (mul_le_mul_of_nonneg_right hs.2 g0)

/-- The mean of the noise increment above the level M. -/
def excess (P : Measure S) (N : S → Counts) (W : S → Noise) (t : Time) (i : ℤ) (M : ℝ) : ℝ :=
  ∫ ω, max (dropAt t i (N ω,W ω) - M) 0 ∂P

lemma excess_tendsto (h : BrownianClocks P N W) (t : Time) (i : ℤ) :
    Tendsto (fun M : ℕ => excess P N W t i M) atTop (𝓝 0) := by
  have m := (drop_measurable t i).comp (pair_measurable h)
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (M : ℕ) ω => max (dropAt t i (N ω,W ω) - M) 0) (f := fun _ => (0 : ℝ))
    (fun ω => dropAt t i (N ω,W ω))
    (fun M => ((m.sub_const _).max measurable_const).aestronglyMeasurable)
    (drop_integrable h t i) (fun M => Eventually.of_forall fun ω => by
      have d : 0 ≤ dropAt t i (N ω,W ω) := abs_nonneg _
      have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) d)
    (Eventually.of_forall fun ω => tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_ge_atTop ⌈dropAt t i (N ω,W ω)⌉₊] with M hM
      exact max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hM))))
  rw [integral_zero] at this
  exact this

/-- The mean of the gain cut at the level M, as a function of the profile. -/
def meanRise (P : Measure S) (N : S → Counts) (W : S → Noise) (v : ℝ) (t : Time) (i : ℤ) (M : ℝ)
    (p : Profile ℝ) : ℝ := ∫ ω, trim M (riseAt v t i (p,(N ω,W ω))) ∂P

variable {M : ℝ}

lemma trim_rise (v : ℝ) (t : Time) (i : ℤ) (M : ℝ) :
    Measurable fun z : Profile ℝ × (Counts × Noise) => trim M (riseAt v t i z) :=
  (trim_continuous M).measurable.comp (rise_measurable v t i)

lemma meanRise_continuous (h : BrownianClocks P N W) (v : ℝ) (t : Time) (i : ℤ) (hM : 0 ≤ M) :
    Continuous (meanRise P N W v t i M) := by
  refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact trim_abs hM _)
    (integrable_const M) ?_
  · exact ((trim_rise v t i M).comp
      (measurable_const.prodMk (pair_measurable h))).aestronglyMeasurable
  · filter_upwards [regular_clocks h] with ω hω
    exact (trim_continuous M).comp (rise_continuous hω v t i)

lemma meanRise_cut (h : BrownianClocks P N W) (v : ℝ) (t : Time) (i : ℤ) (hM : 0 ≤ M) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ k p, |meanRise P N W v t i M p - meanRise P N W v t i M (cutTo k p)| ≤ δ k := by
  classical
  let R : S → ℕ := fun ω => radiusOf (N ω) t {i}
  have mR : AEMeasurable R P :=
    Finset.aemeasurable_fun_sum _ fun y _ =>
      aemeasurable_const.add (depth_aemeasurable h.1 t y)
  have mb (k : ℕ) : AEStronglyMeasurable (fun ω => if k < R ω then 2 * M else 0) P :=
    ((measurable_of_countable fun m : ℕ => if k < m then 2 * M else (0 : ℝ)).comp_aemeasurable
      mR).aestronglyMeasurable
  have bb (k : ℕ) (ω : S) : ‖(if k < R ω then 2 * M else 0 : ℝ)‖ ≤ 2 * M := by
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  refine ⟨fun k => ∫ ω, (if k < R ω then 2 * M else 0) ∂P,?_,fun k p => ?_⟩
  · have := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * M) mb (integrable_const _) (fun k => Eventually.of_forall (bb k))
      (Eventually.of_forall fun ω => tendsto_nhds_of_eventually_eq (by
        filter_upwards [eventually_ge_atTop (R ω)] with k hk
        exact ite_eq_right (not_lt.2 hk)))
    simpa only [integral_zero] using this
  · have m (q : Profile ℝ) : Integrable (fun ω => trim M (riseAt v t i (q,(N ω,W ω)))) P :=
      bounded_integrable ((trim_rise v t i M).comp
        (measurable_const.prodMk (pair_measurable h))).aemeasurable fun _ => trim_abs hM _
    unfold meanRise
    rw [← integral_sub (m p) (m (cutTo k p)),← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (Integrable.of_bound (mb k) (2 * M)
      (Eventually.of_forall (bb k))) ?_
    filter_upwards [regular_clocks h,search_event h.1] with ω hω hd
    rw [Real.norm_eq_abs]
    split_ifs with hk
    · have h₁ := abs_le.1 (trim_abs hM (riseAt v t i (p,(N ω,W ω))))
      have h₂ := abs_le.1 (trim_abs hM (riseAt v t i (cutTo k p,(N ω,W ω))))
      rw [abs_le]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    · refine le_of_eq ?_
      have hR : radiusOf (N ω) t {i} ≤ k := not_lt.1 hk
      have near : i ∈ Finset.Icc (-(k:ℤ)) k := by
        have : i.natAbs + depthAt (N ω) t i ≤ k := by
          simpa only [radiusOf, Finset.sum_singleton] using hR
        rw [Finset.mem_Icc]
        omega
      have same : cutTo k p i = p i := ite_eq_left near
      rw [abs_eq_zero,sub_eq_zero]
      simp only [riseAt]
      rw [stepAt_cut hω hd.2 v hR p (Finset.mem_singleton_self i),same]

/-- From the line at age s the mean of the cut gain is at most the increase of the mean height,
up to the excess of the noise. -/
lemma meanRise_line (h : BrownianClocks P N W) (v : ℝ) (t : Time) (i : ℤ) (hM : 0 ≤ M) {s : ℝ}
    (hs : 0 ≤ s) : ∫ ω, meanRise P N W v t i M (lineProfile N W v s ω) ∂P ≤
      heightMean P N W v i (s+t) - heightMean P N W v i s + excess P N W t i M := by
  have r := restart_mean h v s.toNNReal (trim_rise v t i M) fun _ => trim_abs hM _
  have mx : Measurable fun x : Counts × Noise => max (dropAt t i x - M) 0 :=
    ((drop_measurable t i).sub_const _).max measurable_const
  have pos (x : Counts × Noise) : 0 ≤ dropAt t i x := abs_nonneg _
  have ix : Integrable (fun ω => max (dropAt t i (N ω,W ω) - M) 0) P := by
    refine (drop_integrable h t i).mono' (mx.comp (pair_measurable h)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (pos _)
  have ml : Measurable fun ω => later s.toNNReal (N ω,W ω) :=
    (later_measurable _).comp (pair_measurable h)
  -- the excess on the later inputs has the same mean
  have law := later_law h s.toNNReal
  have ex : ∫ ω, max (dropAt t i (later s.toNNReal (N ω,W ω)) - M) 0 ∂P = excess P N W t i M := by
    rw [excess,← integral_map (f := fun x => max (dropAt t i x - M) 0) ml.aemeasurable
      mx.aestronglyMeasurable,law,integral_map (pair_measurable h).aemeasurable
      mx.aestronglyMeasurable]
  have il : Integrable (fun ω => max (dropAt t i (later s.toNNReal (N ω,W ω)) - M) 0) P := by
    have a := (integrable_map_measure (f := fun ω => (N ω,W ω)) (μ := P)
      (g := fun x => max (dropAt t i x - M) 0) mx.aestronglyMeasurable
      (pair_measurable h).aemeasurable).2 ix
    rw [← law] at a
    exact (integrable_map_measure mx.aestronglyMeasurable ml.aemeasurable).1 a
  have i₁ := line_integrable h v (s+t) i
  have i₂ := line_integrable h v s i
  calc _ = ∫ ω, meanRise P N W v t i M (lineAt v s.toNNReal (N ω,W ω)) ∂P :=
        integral_congr_ae ((lineProfile_ae h v s).mono fun ω e => by simp only [e])
    _ = _ := r.symm
    _ ≤ ∫ ω, (evolveAt (N ω) (W ω) v (s+t) 0 i - evolveAt (N ω) (W ω) v s 0 i +
          max (dropAt t i (later s.toNNReal (N ω,W ω)) - M) 0) ∂P := by
        refine integral_mono_ae (bounded_integrable ((trim_rise v t i M).comp
          (((lineAt_measurable v s.toNNReal).comp (pair_measurable h)).prodMk ml)).aemeasurable
            fun _ => trim_abs hM _) ((i₁.sub i₂).add il) ?_
        filter_upwards [regular_clocks h,noise_continuous h] with ω hω hw
        have cw (j : ℤ) : Continuous ((later s.toNNReal (N ω,W ω)).2 j) :=
          ((hw j).comp (continuous_const.add continuous_id)).sub continuous_const
        have low := rise_drop (hω.later s.toNNReal) cw v t i (lineAt v s.toNNReal (N ω,W ω))
        have up := trim_upper (M := M) low
        have e : riseAt v t i (lineAt v s.toNNReal (N ω,W ω),later s.toNNReal (N ω,W ω)) =
            evolveAt (N ω) (W ω) v (s+t) 0 i - evolveAt (N ω) (W ω) v s 0 i := by
          rw [rise_restart hω,evolveAt_step hω,evolveAt_step hω,
            Real.toNNReal_add hs t.coe_nonneg,Real.toNNReal_coe]
        rw [← e]
        exact up
    _ = _ := by
        have i₃ : Integrable (fun ω => evolveAt (N ω) (W ω) v (s+t) 0 i -
          evolveAt (N ω) (W ω) v s 0 i) P := i₁.sub i₂
        rw [integral_add i₃ il,integral_sub i₁ i₂,ex]
        rfl

/-- The cut gain under a local limit. -/
lemma limit_rise (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (t : Time) (i : ℤ) (hM : 0 ≤ M) :
    ∫ p, meanRise P N W v t i M p ∂μ ≤ t * g v + excess P N W t i M := by
  have hμ := hl.1
  obtain ⟨T,hT,hTt,lim⟩ := hl.2.2
  obtain ⟨δ,hδ,cut⟩ := meanRise_cut h v t i hM
  let K := meanRise P N W v t i M
  let m := heightMean P N W v i
  let X := excess P N W t i M
  have Kc : Continuous K := meanRise_continuous h v t i hM
  have KM (p : Profile ℝ) : |K p| ≤ M := mean_bound (Eventually.of_forall fun _ => trim_abs hM _)
  have g0 : 0 ≤ g v := by
    have := (heightMean_nonneg h v i 1).trans (heightMean_le h hg v i zero_le_one)
    linarith
  have t0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have line (s : ℝ) : AEMeasurable (lineProfile N W v s) P :=
    ((lineAt_measurable v s.toNNReal).comp (pair_measurable h)).aemeasurable.congr
      (EventuallyEq.symm (lineProfile_ae h v s))
  have one (k : ℕ) : ∫ p, K p ∂μ ≤ t * g v + X + 2 * δ k := by
    have cc : Continuous fun p => K (cutTo k p) := Kc.comp (cutTo_continuous k)
    obtain ⟨int,conv⟩ := lim _ cc ⟨M,fun p => KM _⟩ ⟨Finset.Icc (-(k:ℤ)) k,fun p q e => by
      simp only [cutTo_local k p q e]⟩
    have near : ∫ p, K p ∂μ ≤ ∫ p, K (cutTo k p) ∂μ + δ k := by
      have := (abs_le.1 (mean_close (bounded_integrable Kc.measurable.aemeasurable KM)
        (bounded_integrable (κ := μ) cc.measurable.aemeasurable fun p => KM _) (cut k))).2
      linarith
    have each (s : ℝ) (hs : 0 ≤ s) : ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P ≤
        m (s+t) - m s + (X + δ k) := by
      have a := (abs_le.1 (mean_close
        (bounded_integrable (Kc.measurable.comp_aemeasurable (line s)) fun _ => KM _)
        (bounded_integrable (cc.measurable.comp_aemeasurable (line s)) fun _ => KM _)
        fun ω => cut k (lineProfile N W v s ω))).1
      have b := meanRise_line h v t i hM hs
      simp only [Function.comp_apply] at a
      change ∫ ω, K (lineProfile N W v s ω) ∂P ≤ _ at b
      linarith
    have avg (j : ℕ) : (∫ s in Icc 0 (T j), ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P) / T j ≤
        t * g v + X + δ k + t * (t * g v) / T j := by
      have pT := hT j
      obtain ⟨mv,le⟩ := window_move pT.le t0 (heightMean_nonneg h v i) g0
        (fun s hs => heightMean_le h hg v i hs) (heightMean_integrable h hg v i (T j + t))
      have hm := heightMean_integrable h hg v i (T j)
      have c : IntegrableOn (fun _ : ℝ => X + δ k) (Icc 0 (T j)) := integrableOn_const (by simp)
      have a : ∫ s in Icc 0 (T j), ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P ≤
          ∫ s in Icc 0 (T j), (m (s+t) - m s + (X + δ k)) :=
        setIntegral_mono_on (int j) ((mv.sub hm).add c) measurableSet_Icc fun s hs => each s hs.1
      have i₃ : IntegrableOn (fun s => m (s+t) - m s) (Icc 0 (T j)) := mv.sub hm
      rw [integral_add i₃ c,integral_sub mv hm] at a
      have k₁ : ∫ _ in Icc 0 (T j), (X + δ k) = T j * (X + δ k) := by simp [pT.le]
      rw [k₁] at a
      rw [div_le_iff₀ pT]
      have e : (t * g v + X + δ k + t * (t * g v) / T j) * T j =
          t * ((T j + t) * g v) + T j * (X + δ k) := by
        field_simp
        ring
      rw [e]
      linarith
    have top : Tendsto (fun j => t * g v + X + δ k + t * (t * g v) / T j) atTop
        (𝓝 (t * g v + X + δ k + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hTt)
    have := le_of_tendsto_of_tendsto' conv top avg
    linarith
  have fin : Tendsto (fun k => t * g v + X + 2 * δ k) atTop (𝓝 (t * g v + X + 2 * 0)) :=
    tendsto_const_nhds.add (hδ.const_mul 2)
  have := ge_of_tendsto' fin one
  rwa [mul_zero,add_zero] at this

/-- **The mean gain is at most t g(v).** Under every local limit at every slope the gain at each
site in time t is integrable, and its mean is at most t g(v). -/
theorem limit_gain (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    {t : ℝ} (ht : 0 ≤ t) (i : ℤ) :
    Integrable (fun z : Profile ℝ × S => evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) (μ.prod P) ∧
      (∫ z, (evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) ∂μ.prod P) ≤ t * g v := by
  have hμ := hl.1
  let u := t.toNNReal
  have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
  let Y : Profile ℝ × S → ℝ := fun z => riseAt v u i (z.1,(N z.2,W z.2))
  let D : Profile ℝ × S → ℝ := fun z => dropAt u i (N z.2,W z.2)
  have mz : Measurable fun z : Profile ℝ × S => (z.1,(N z.2,W z.2)) :=
    measurable_fst.prodMk ((pair_measurable h).comp measurable_snd)
  have mY : Measurable Y := (rise_measurable v u i).comp mz
  have mD : Measurable D := (drop_measurable u i).comp ((pair_measurable h).comp measurable_snd)
  have iD : Integrable D (μ.prod P) := (drop_integrable h u i).comp_snd μ
  have D0 (z) : 0 ≤ D z := abs_nonneg _
  have low : ∀ᵐ z ∂μ.prod P, -D z ≤ Y z := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h),
      Measure.quasiMeasurePreserving_snd.ae (noise_continuous h)] with z a b
    exact rise_drop a b v u i z.1
  let E := ∫ z, D z ∂μ.prod P
  have E0 : 0 ≤ E := integral_nonneg D0
  have mc (M : ℕ) : Measurable fun z => trim M (Y z) := (trim_continuous M).measurable.comp mY
  have ic (M : ℕ) : Integrable (fun z => trim M (Y z)) (μ.prod P) :=
    bounded_integrable (mc M).aemeasurable fun _ => trim_abs M.cast_nonneg _
  have cutted (M : ℕ) : ∫⁻ z, ENNReal.ofReal (trim M (Y z) + D z) ∂μ.prod P ≤
      ENNReal.ofReal (t * g v + excess P N W u i M + E) := by
    have int : Integrable (fun z => trim M (Y z) + D z) (μ.prod P) := (ic M).add iD
    have nonneg : 0 ≤ᵐ[μ.prod P] fun z => trim M (Y z) + D z := low.mono fun z hz => by
      have := trim_lower (M := M) M.cast_nonneg (D0 z) hz
      simp only [Pi.zero_apply]
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal int nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (ic M) iD,integral_prod _ (ic M)]
    have := limit_rise h hg hl u i (M := M) M.cast_nonneg
    rw [hu] at this
    exact add_le_add this le_rfl
  have whole : ∫⁻ z, ENNReal.ofReal (Y z + D z) ∂μ.prod P ≤ ENNReal.ofReal (t * g v + E) := by
    have conv (z) : Tendsto (fun M : ℕ => ENNReal.ofReal (trim M (Y z) + D z)) atTop
        (𝓝 (ENNReal.ofReal (Y z + D z))) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop ⌈|Y z|⌉₊] with M hM
      rw [trim_eq (Nat.ceil_le.1 hM)]
    have right : Tendsto (fun M : ℕ => ENNReal.ofReal (t * g v + excess P N W u i M + E)) atTop
        (𝓝 (ENNReal.ofReal (t * g v + 0 + E))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds.add (excess_tendsto h u i)).add tendsto_const_nhds)
    calc _ = ∫⁻ z, liminf (fun M : ℕ => ENNReal.ofReal (trim M (Y z) + D z)) atTop ∂μ.prod P :=
          lintegral_congr fun z => (conv z).liminf_eq.symm
      _ ≤ liminf (fun M : ℕ => ∫⁻ z, ENNReal.ofReal (trim M (Y z) + D z) ∂μ.prod P) atTop :=
          lintegral_liminf_le fun M => ENNReal.measurable_ofReal.comp ((mc M).add mD)
      _ ≤ liminf (fun M : ℕ => ENNReal.ofReal (t * g v + excess P N W u i M + E)) atTop :=
          liminf_le_liminf (Eventually.of_forall cutted)
      _ = _ := by rw [right.liminf_eq,add_zero]
  have pos : 0 ≤ᵐ[μ.prod P] fun z => Y z + D z := low.mono fun z hz => by
    simp only [Pi.zero_apply]
    linarith
  have iS : Integrable (fun z => Y z + D z) (μ.prod P) := by
    refine ⟨(mY.add mD).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal pos]
    exact whole.trans_lt ENNReal.ofReal_lt_top
  have iY : Integrable Y (μ.prod P) := (iS.sub iD).congr (Eventually.of_forall fun z => by simp)
  have g0 : 0 ≤ g v := by
    have := (heightMean_nonneg h v i 1).trans (heightMean_le h hg v i zero_le_one)
    linarith
  have le : ∫ z, Y z ∂μ.prod P ≤ t * g v := by
    have a : ∫ z, (Y z + D z) ∂μ.prod P ≤ t * g v + E := by
      rw [integral_eq_lintegral_of_nonneg_ae pos (mY.add mD).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) whole
    rw [integral_add iY iD] at a
    linarith
  have same : Y =ᵐ[μ.prod P] fun z => evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
    simp only [Y, riseAt]
    rw [evolveAt_step hz]
  exact ⟨iY.congr same,(integral_congr_ae same).symm.trans_le le⟩

end Mean

end TetrominoDeposition.Mix.ZeroRays
