/-
Le Chen. T:sh-order. The speed of the anchors is half that of the columns, and
the mean scores stay close to it. Book, Chapter 20. The named input is Q0, `Sh.AnchorLayer`.
-/
module

public import TetrominoDeposition.Sh.AnchorRing
public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Cell.BiasScale

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {a t : Time} {i : ℤ} {u : ℝ}

/-- The physical column with the clocks N. -/
def column (N : Ω → Counts) (t : Time) (u : ℝ) (i : ℤ) (ω : Ω) : ℝ := columnScore (N ω) t u i

lemma square_inputs (hN : Clocks P N) :
    Inputs (Measure.dirac ((10, false) : Mark)) P N (fun _ _ => (10, false)) :=
  physicalInputs Ω P N hN _ (.inl rfl)

lemma column_int (hN : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) : Integrable (column N t u i) P :=
  fromZero_int (square_inputs hN) .output (2*u) i t

lemma score_int (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    Integrable (anchorScore N t u i) P := by
  obtain ⟨C, -, k⟩ := hA.2.2.2.1.1 1 (span (initialWindow t))
  exact memLp_one_iff_integrable.mp
    ((k 1 ⟨zero_lt_one, le_rfl⟩ Ω P N hN (initialWindow t) le_rfl).1 i .output u).1

lemma column_mean_le (hN : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    ∫ ω, column N t u i ω ∂P ≤ 2 * (t * anchorSpeed P N u) := by
  have k := mean_below_speed (square_inputs hN) .output (2*u) i t
  have e : lineSpeed P N (fun _ _ => (10, false)) .output (2*u) = 2 * anchorSpeed P N u := by
    simp only [anchorSpeed, velocity]; ring
  rw [e] at k
  exact k.trans_eq (by ring)

lemma column_nonneg (hN : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    0 ≤ᵐ[P] column N t u i := by
  filter_upwards [search_event hN] with ω h using column_ge h.1 h.2 t u i

omit [IsProbabilityMeasure P] in
/-- The clock at i has no ring in (a,t] with probability e^(-(t-a)). -/
lemma no_ring (hN : Clocks P N) (hat : a ≤ t) (i : ℤ) :
    P.real {ω | N ω i t - N ω i a = 0} = Real.exp (-((t:ℝ) - a)) := by
  let f := fun ω => N ω i t - N ω i a
  have hm : Measurable f := hN.1.eval.eval.sub hN.1.eval.eval
  change (P (f ⁻¹' {0})).toReal = _
  rw [← Measure.map_apply hm (measurableSet_singleton _), ← measureReal_def,
    show P.map f = _ from (hN.2.2.2.2 i a t hat).map_eq, poissonMeasure_real_singleton,
    NNReal.coe_sub hat]
  simp

lemma column_future (hN : Clocks P N) (hat : a ≤ t) (u : ℝ) (i : ℤ) :
    IndepFun (column N a u i) (fun ω => N ω i t - N ω i a) P := by
  have k := ((markedRestart.2 _ Ω P N _ (square_inputs hN) a).1)
  have m1 : Measurable fun x : (Counts × Marks) × History a =>
      (x.2 i ⟨initialWindow a, le_rfl⟩ .output (2*u)).1 := by fun_prop
  have m2 : Measurable fun x : (Counts × Marks) × ScoreField => x.1.1 i (t-a) := by fun_prop
  have q := k.comp m1 m2
  refine q.congr (ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_)
  simp [Function.comp, resumeAt, add_tsub_cancel_of_le hat]

/-- The lower half of the envelope comparison. The initial shift costs nothing. -/
lemma envelope_mean (hA : AnchorLayer.{u}) (hN : Clocks P N) (hat : a ≤ t) (u : ℝ) (i : ℤ) :
    (1 - Real.exp (-((t:ℝ) - a))) * ((∫ ω, column N a u i ω ∂P) / 2) ≤
      ∫ ω, anchorScore N t u i ω ∂P := by
  let f := fun ω => N ω i t - N ω i a
  have hm : Measurable f := hN.1.eval.eval.sub hN.1.eval.eval
  let J : ℕ → ℝ := fun k => if k = 0 then 0 else 1
  have mJ : Measurable J := measurable_from_top
  have ind := (column_future hN hat u i).comp measurable_id mJ
  have hJ : ∫ ω, J (f ω) ∂P = 1 - Real.exp (-((t:ℝ) - a)) := by
    have e : (fun ω => J (f ω)) = fun ω => 1 - {ω | f ω = 0}.indicator (1 : Ω → ℝ) ω := by
      funext ω; by_cases h : f ω = 0 <;> simp [J, h]
    have ms : MeasurableSet {ω | f ω = 0} := hm (measurableSet_singleton 0)
    have q := integral_sub (integrable_const (1:ℝ))
      ((integrable_const (μ := P) (1:ℝ)).indicator ms)
    have o : ∫ ω, {ω | f ω = 0}.indicator (fun _ => (1:ℝ)) ω ∂P = P.real {ω | f ω = 0} :=
      integral_indicator_one ms
    rw [o, no_ring hN hat, integral_const, probReal_univ, one_smul] at q
    rw [e]
    exact q
  have iJ : Integrable (fun ω => J (f ω)) P := by
    refine Integrable.of_bound (mJ.comp hm).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    by_cases h : f ω = 0 <;> simp [J, h]
  have e := ind.integral_fun_mul_eq_mul_integral (column_int hN a u i).aestronglyMeasurable
    iJ.aestronglyMeasurable
  have ip : Integrable (fun ω => column N a u i ω * J (f ω)) P :=
    ind.integrable_mul (column_int hN a u i) iJ
  have low : (fun ω => column N a u i ω * J (f ω) / 2) ≤ᵐ[P] anchorScore N t u i := by
    filter_upwards [search_event hN, column_nonneg hN a u i] with ω hg h0
    by_cases h : f ω = 0
    · simp only [J, h, ite_true, mul_zero, zero_div]
      exact score_nonneg hg.1 hg.2 t u i
    · have k := column_le_score hg.1 hat (show N ω i a < N ω i t by simp only [f] at h; omega) u
      simp only [J, h, ite_false, mul_one]
      exact (le_add_of_nonneg_left zero_le_one).trans k
  have k := integral_mono_ae (ip.div_const 2) (score_int hA hN t u i) low
  rw [integral_div] at k
  refine le_trans (le_of_eq ?_) k
  rw [show (∫ ω, column N a u i ω * J (f ω) ∂P) =
    (∫ ω, column N a u i ω ∂P) * ∫ ω, J (f ω) ∂P from e, hJ]
  ring

/-- m_t(u) ≤ t g(u), from the least upper bound over positive times. -/
lemma mean_le (hA : AnchorLayer.{u}) (hN : Clocks P N) {g : ℝ → ℝ}
    (hg : AnchorSpeedOn.{u} 1 g) (t : Time) (u : ℝ) : anchorMean P N t u ≤ t * g u := by
  obtain ⟨lub, -⟩ := hg Ω P N hN .output 0 u
  change fieldMean 1 P N .output 0 t u ≤ _
  rcases eq_or_ne t 0 with rfl | ht
  · have k := (hA.2.2.2.2.2.2.1 1 ⟨zero_lt_one, le_rfl⟩ Ω P N hN .output 0).1 0 0 u
    rw [add_zero] at k
    rw [NNReal.coe_zero, zero_mul]
    linarith
  · have h0 : 0 < t := pos_iff_ne_zero.mpr ht
    have k := lub.1 (mem_image_of_mem _ (show t ∈ Ioi 0 from h0))
    rw [div_le_iff₀ (NNReal.coe_pos.mpr h0)] at k
    linarith

/-- g(u) = v(2u)/2 is the speed of Q0 at reward one. -/
lemma speed_eq (hA : AnchorLayer.{u}) (hN : Clocks P N) {g : ℝ → ℝ}
    (hg : AnchorSpeedOn.{u} 1 g) (u : ℝ) : anchorSpeed P N u = g u := by
  obtain ⟨lub, lim⟩ := hg Ω P N hN .output 0 u
  have hμ : 0 < Measure.dirac ((10, false) : Mark) {g | interacting g} := by
    rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    have : ((10, false) : Mark) ∈ {g | interacting g} := .inr ⟨1, by decide, by norm_num⟩
    simp [this]
  have L := ((commonVelocity _ hμ Ω P N _ (square_inputs hN)).2.1 .output (2*u) 0).2
  have L' : Tendsto (fun t : Time => (∫ ω, column N t u 0 ω ∂P) / 2 / t) atTop
      (𝓝 (anchorSpeed P N u)) := by
    refine (L.div_const 2).congr fun t => ?_
    change (∫ ω, column N t u 0 ω ∂P) / t / 2 = _
    ring
  have up (t : Time) := mean_le hA hN hg t u
  apply le_antisymm
  · have step (r : Time) : (1 - Real.exp (-(r:ℝ))) * anchorSpeed P N u ≤ g u := by
      have l1 := L'.const_mul (1 - Real.exp (-(r:ℝ)))
      have tt : Tendsto (fun t : Time => (t:ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have l2 : Tendsto (fun t : Time => g u + r * g u / t) atTop (𝓝 (g u)) := by
        simpa using tendsto_const_nhds.add (tt.const_div_atTop (r * g u))
      refine le_of_tendsto_of_tendsto l1 l2 ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' : (0:ℝ) < t := ht
      have k := (envelope_mean hA hN
        (le_add_of_nonneg_right (zero_le (a := r)) : t ≤ t + r) u 0).trans (up (t+r))
      rw [NNReal.coe_add, add_sub_cancel_left] at k
      rw [← mul_div_assoc, div_le_iff₀ ht']
      field_simp at k ⊢
      linarith
    have rr : Tendsto (fun r : Time => (1 - Real.exp (-(r:ℝ))) * anchorSpeed P N u) atTop
        (𝓝 ((1 - 0) * anchorSpeed P N u)) :=
      (tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (NNReal.tendsto_coe_atTop.mpr tendsto_id))).mul_const _
    simpa using le_of_tendsto rr (Eventually.of_forall step)
  · have tt : Tendsto (fun t : Time => (t:ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
    have l2 : Tendsto (fun t : Time => (∫ ω, column N t u 0 ω ∂P) / 2 / t + |u| / t) atTop
        (𝓝 (anchorSpeed P N u)) := by
      simpa using L'.add (tt.const_div_atTop |u|)
    refine le_of_tendsto_of_tendsto' lim l2 fun t => ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ t.coe_nonneg
    have k := integral_mono_ae (score_int hA hN t u 0)
      (((column_int hN t u 0).div_const 2).add (integrable_const |u|))
      ((search_event hN).mono fun ω h => score_le_column h.1 t u 0)
    simp only [Pi.add_apply] at k
    rw [integral_add ((column_int hN t u 0).div_const 2) (integrable_const _), integral_div] at k
    simp only [integral_const, probReal_univ, one_smul] at k
    exact k

end TetrominoDeposition.Sh
