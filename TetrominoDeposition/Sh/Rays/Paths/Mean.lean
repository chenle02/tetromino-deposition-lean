/- Le Chen. Mean deviation on [0,∞). The score is locally constant at any fixed age,
almost surely. E1 supplies integrability and unbounded spread. -/
module

public import TetrominoDeposition.Sh.Rays.Tails.Facts
public import TetrominoDeposition.Mix.ZeroMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Rays.Strip

open Graphical Cell

open Tail

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {a t : Time}

/-- With unit rewards a stationary extension never lowers a score. -/
lemma increasing (hn : good n) (b : ℝ) (hat : a ≤ t) :
    score 1 n full 0 (initialWindow a) .output b ≤
      score 1 n full 0 (initialWindow t) .output b := by
  obtain ⟨x,v,hp,e⟩ := (score_greatest hn a b 0).1
  obtain ⟨q,hq⟩ := hop_stay hn a t 0
  have := (score_greatest hn t b 0).2 ⟨x,_,hq.join hp bot_le hat,rfl⟩
  linarith [hq.nonneg]

lemma constant_of_quiet (hn : good n) (b : ℝ) (hat : a ≤ t)
    (h : ∀ r ∈ Ioc a t, ¬cover n (marks full) 0 r) :
    score 1 n full 0 (initialWindow a) .output b =
      score 1 n full 0 (initialWindow t) .output b := by
  refine (increasing hn b hat).antisymm ?_
  obtain ⟨x,v,hp,e⟩ := (score_greatest hn t b 0).1
  obtain ⟨z,q,p,⟨_,⟨_,hl⟩,rfl⟩,he,rfl⟩ := hp.split bot_le hat
  cases hl with
  | stop =>
    have := (score_greatest hn a b 0).2 ⟨x,p,he,rfl⟩
    rw [e]
    simpa [reward] using this
  | @step _ _ r i g _ _ _ _ hr hf hx => exact (h r hr ⟨i,g,hf,hx⟩).elim

lemma locally_constant (hn : good n) (b : ℝ) (hq : ¬ring n 0 t) :
    ∀ᶠ r in 𝓝 t, score 1 n full 0 (initialWindow r) .output b =
      score 1 n full 0 (initialWindow t) .output b := by
  obtain ⟨T,hT⟩ := exists_gt t
  have sep : ∀ᶠ r in 𝓝 t, ∀ v ∈ {v | v ≤ T ∧ cover n (marks full) 0 v},
      (v < r ∧ v < t) ∨ (r < v ∧ t < v) := by
    refine (cover_finite hn.1 (marks full) 0 T).eventually_all.mpr fun v hv => ?_
    rcases lt_trichotomy v t with h|rfl|h
    · filter_upwards [lt_mem_nhds h] with r hr using Or.inl ⟨hr,h⟩
    · exact (hq (cover_iff.mp hv.2)).elim
    · filter_upwards [gt_mem_nhds h] with r hr using Or.inr ⟨hr,h⟩
  filter_upwards [sep,gt_mem_nhds hT] with r hr hrT
  rcases le_total r t with h|h
  · refine constant_of_quiet hn b h fun v hv hc => ?_
    rcases hr v ⟨hv.2.trans hT.le,hc⟩ with j|j
    · exact j.1.not_ge hv.1.le
    · exact j.2.not_ge hv.2
  · refine (constant_of_quiet hn b h fun v hv hc => ?_).symm
    rcases hr v ⟨hv.2.trans hrT.le,hc⟩ with j|j
    · exact j.2.not_ge hv.1.le
    · exact j.1.not_ge hv.2

lemma mean_continuous (h : Clocks P N) (b : ℝ)
    (hi : ∀ t u i, Integrable (anchorScore N t u i) P) :
    ContinuousOn (scoreMean P N b) (Ici 0) := by
  intro s hs
  let g := anchorSpeed P N b
  let T := (s+1).toNNReal
  let H := fun ω => |anchorScore N T b 0 ω| + (s+1)*|g|
  have iH : Integrable H P := (hi _ _ _).abs.add (integrable_const _)
  let f := fun r : ℝ => fun ω => |anchorScore N r.toNNReal b 0 ω - r*g|
  change Tendsto (fun r => ∫ ω, f r ω ∂P) (𝓝[Ici 0] s) (𝓝 (∫ ω, f s ω ∂P))
  refine tendsto_integral_filter_of_dominated_convergence H ?_ ?_ iH ?_
  · exact Eventually.of_forall fun r =>
      ((hi r.toNNReal b 0).sub (integrable_const (r*g))).abs.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one s))]
      with r (hr : 0 ≤ r) hr'
    filter_upwards [search_event h] with ω hω
    have m : anchorScore N r.toNNReal b 0 ω ≤ anchorScore N T b 0 ω :=
      increasing hω.1 b (Real.toNNReal_mono hr'.le)
    have hz : 0 ≤ anchorScore N r.toNNReal b 0 ω := by
      obtain ⟨p,hp⟩ := hop_stay hω.1 0 r.toNNReal 0
      have a := (score_greatest hω.1 r.toNNReal b 0).2 ⟨0,p,hp,rfl⟩
      exact hp.nonneg.trans (by simpa [anchorScore] using a)
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hz]
      exact m.trans (le_abs_self _)
    · rw [abs_mul,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right hr'.le (abs_nonneg _)
  · filter_upwards [search_event h,quiet_at h 0 s.toNNReal] with ω hn hq
    have c : Tendsto (fun r : ℝ => anchorScore N r.toNNReal b 0 ω) (𝓝[Ici 0] s)
        (𝓝 (anchorScore N s.toNNReal b 0 ω)) :=
      tendsto_const_nhds.congr' ((continuous_real_toNNReal.continuousWithinAt.tendsto.eventually
        (locally_constant hn.1 b hq)).mono fun _ e => e.symm)
    exact (c.sub (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const g))).abs

lemma unbounded_scale :
    Tendsto (fun s : ℝ => s / Real.log (2+s)) atTop atTop := by
  have h : Tendsto (fun s : ℝ => Real.log (2+s)/s) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_left _ 2 tendsto_id)
      simpa only [Function.comp_def,id_eq,pow_one,one_mul,
        show ∀ x : ℝ, 2+x + -2 = x from fun x => by ring] using h
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs using
        div_pos (Real.log_pos (by linarith)) hs
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp h

lemma mean_unbounded (h : Clocks P N) (hg : AnchorGrowth.{u}) (b : ℝ) :
    ¬ BddAbove (scoreMean P N b '' Ici 0) := by
  rintro ⟨M,hM⟩
  obtain ⟨c,hc,lower⟩ := hg.1
  obtain ⟨_,shape⟩ := hg.2.1
  have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp
    unbounded_scale).const_mul_atTop hc
  obtain ⟨s,hs,hbig⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (ht.eventually_gt_atTop (1+2*M))).exists
  have he := Real.coe_toNNReal s (by linarith)
  have hi := (shape Ω P N h).2.1 s.toNNReal b 0
  have bound := (lower Ω P N h s.toNNReal (by exact_mod_cast (show (2:ℝ) ≤ s.toNNReal by
    rwa [he])) b).2
  rw [he] at bound
  let m := anchorMean P N s.toNNReal b
  let d := s * anchorSpeed P N b
  have a : anchorMad P N s.toNNReal b ≤ scoreMean P N b s + |d-m| :=
    Mix.ZeroTails.size_shift hi m d
  have diff : |d-m| ≤ scoreMean P N b s := by
    rw [abs_sub_comm]
    have e : m - d = ∫ ω, (anchorScore N s.toNNReal b 0 ω - d) ∂P := by
      rw [integral_sub hi (integrable_const _)]
      simp [m,anchorMean]
    rw [e]
    exact abs_integral_le_integral_abs
  have k : scoreMean P N b s ≤ M := hM (mem_image_of_mem _ (show s ∈ Ici (0:ℝ) by
    exact (by linarith : 0 ≤ s)))
  simp only [Function.comp_apply] at hbig
  linarith

end TetrominoDeposition.Sh.Rays.Strip
