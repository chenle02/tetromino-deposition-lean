/-
Le Chen. Proof of `UniformReturnSupply`, fourth part: the S noise at one
site is low on some end piece of a unit interval with chance at most 2 exp(-c²/2). Only the
lower side has such a bound with one constant for all fractions. Book, Chapter 19,
L:mix-n-f08, "One marginal".
-/
module

public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.RedrawMax
public import TetrominoDeposition.Mix.RedrawMesh

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Bridge
open Ages (Diagram)

/-- e^(-x) ≤ 1 - x + x²/2 for x ≥ 0. -/
lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x^2/2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have h0 : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  have h1 := mul_le_mul_of_nonneg_left h h0
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right (h2.le.trans (le_trans ?_ h1)) (Real.exp_pos x)
  nlinarith [sq_nonneg (x^2)]

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The S marks on the sticky clock have Poisson increments. -/
lemma tick_law (i : ℤ) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => tick X false ω i t - tick X false ω i s) (poissonMeasure (rate X * (t - s)))
      X.law := by
  obtain ⟨-,-,-,hl,-,-⟩ := Cell.independentStreams.2 X.α S X.law X.N X.B X.clocks
  have h := hl (i,false) _ _ ((clock X).monotone hst)
  rwa [clock_sub X s t, show Cell.intensity X.α (i,false).2 = 1 - Cell.fraction X.α from rfl,
    mul_comm (t-s), ← mul_assoc] at h

/-- The exponential moment of the deficit, with the constant 1/2 at every level z ≥ 0. -/
theorem deficit_exp (i : ℤ) {s t : Time} (hst : s ≤ t) {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (z * (sNoise X ω i s - sNoise X ω i t))) ∂X.law) ≤
      ENNReal.ofReal (Real.exp (z^2/2 * ((t:ℝ) - s))) := by
  have hl := tick_law X i hst
  set r : ℝ≥0 := rate X * (t - s) with hr
  have hr' : (r:ℝ) = rate X * ((t:ℝ) - s) := by rw [hr, NNReal.coe_mul, NNReal.coe_sub hst]
  let F : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (Real.exp (z * X.d * r) * Real.exp (-(z * X.d) * (k:ℝ)))
  have he : (fun ω => ENNReal.ofReal (Real.exp (z * (sNoise X ω i s - sNoise X ω i t)))) =ᵐ[X.law]
      fun ω => F (tick X false ω i t - tick X false ω i s) := by
    filter_upwards [tick_paths X] with ω h
    have hm := (h false i).2.1 hst
    change _ = ENNReal.ofReal _
    rw [← Real.exp_add, Nat.cast_sub hm, hr']
    congr 2
    simp only [sNoise, clock_eq, Diagram.drift, rate_coe]
    change z * (X.d * (tick X false ω i s : ℝ) - _ - (X.d * (tick X false ω i t : ℝ) - _)) = _
    ring
  have hI := Cell.Edge.integrable_poisson_exp r (-(z * X.d))
  rw [lintegral_congr_ae he, ← lintegral_map' (f := F) (measurable_of_countable _).aemeasurable
    hl.aemeasurable, hl.map_eq, ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
      (ae_of_all _ fun _ => by positivity), integral_const_mul, Cell.Edge.integral_poisson_exp,
    ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hd : 0 ≤ X.d := (d_pos X).le
  have hs : 0 ≤ (t:ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_le (mul_nonneg hz hd)) r.2
  have h2 : (rate X : ℝ) * X.d^2 ≤ 1 := by
    rw [rate_coe, Diagram.d, Real.sq_sqrt X.pos.le, div_mul_cancel₀ _ X.pos.ne']
    linarith [X.pos]
  have h3 : (r:ℝ) * (z * X.d)^2/2 ≤ z^2/2 * ((t:ℝ) - s) := by
    rw [hr']
    calc _ = (rate X : ℝ) * X.d^2 * (z^2/2 * ((t:ℝ) - s)) := by ring
      _ ≤ 1 * (z^2/2 * ((t:ℝ) - s)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := one_mul _
  change (r:ℝ) * _ ≤ (r:ℝ) * _ at h1
  linarith

/-- A bound for every m holds for the event that all large m see. -/
lemma eventually_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω} {p : ℝ≥0∞}
    (h : ∀ m, P (E m) ≤ p) : P {ω | ∀ᶠ m in atTop, ω ∈ E m} ≤ p := by
  let U : ℕ → Set Ω := fun l => ⋂ m ≥ l, E m
  have hU : Monotone U := fun l l' hl ω hω =>
    mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hω m (hl.trans hm)
  have hsub : {ω | ∀ᶠ m in atTop, ω ∈ E m} ⊆ ⋃ l, U l := by
    intro ω hm
    obtain ⟨l, hl⟩ := eventually_atTop.mp hm
    exact mem_iUnion.mpr ⟨l, mem_iInter₂.mpr hl⟩
  refine (measure_mono hsub).trans ?_
  rw [hU.measure_iUnion]
  exact iSup_le fun l => (measure_mono (iInter₂_subset l le_rfl)).trans (h l)

/-- A strict lower level at an age is kept at the ages of fine grids just after it. -/
lemma cadlag_grid {f : Time → ℝ} (hf : IsCadlag f) {v : Time} {c L : ℝ} (hc : f v < c)
    {G : ℕ → ℕ → Time} (hG : ∀ m, ∃ k ≤ 2^m, v ≤ G m k ∧ (G m k : ℝ) ≤ v + L/2^m) :
    ∀ᶠ m : ℕ in atTop, ∃ k ≤ 2^m, f (G m k) ≤ c := by
  have h1 : ∀ᶠ s in 𝓝[>] v, f s < c :=
    (hf.isRightContinuous v).tendsto.eventually (gt_mem_nhds hc)
  obtain ⟨u,hu,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one v)).mp h1
  have hlim : Tendsto (fun m : ℕ => (v:ℝ) + L / 2^m) atTop (𝓝 (v + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (NNReal.coe_lt_coe.mpr hu))] with m hm
  obtain ⟨k,hk,h2,h3⟩ := hG m
  refine ⟨k,hk,?_⟩
  rcases h2.eq_or_lt with h | h
  · rw [← h]; exact hc.le
  · exact (hsub ⟨h,NNReal.coe_lt_coe.mp (h3.trans_lt hm)⟩).le

/-- The grid of 2^m cells from A up to B. -/
def rises (A B : Time) (m j : ℕ) : Time := A + B - halves A B m j

variable {A B v : Time}

lemma halves_le (A B : Time) (m j : ℕ) : halves A B m j ≤ B := tsub_le_self

lemma rises_coe (A B : Time) (m j : ℕ) : (rises A B m j : ℝ) = A + B - halves A B m j := by
  rw [rises, NNReal.coe_sub ((halves_le A B m j).trans le_add_self), NNReal.coe_add]

lemma rises_mono (A B : Time) (m : ℕ) : Monotone (rises A B m) := fun _ _ h =>
  tsub_le_tsub_left (grid_anti A B m h) _

lemma rises_zero (A B : Time) (m : ℕ) : rises A B m 0 = A := by
  rw [rises, grid_zero, add_tsub_cancel_right]

lemma rises_last (hAB : A ≤ B) (m : ℕ) : rises A B m (2^m) = B := by
  rw [rises, grid_last hAB, add_tsub_cancel_left]

lemma rises_near (hAB : A ≤ B) (m : ℕ) (hv : v ∈ Icc A B) :
    ∃ k ≤ 2^m, v ≤ rises A B m k ∧ (rises A B m k : ℝ) ≤ v + ((B : ℝ) - A) / 2^m := by
  classical
  have h : ∃ k, v ≤ rises A B m k := ⟨2^m,by rw [rises_last hAB]; exact hv.2⟩
  refine ⟨Nat.find h,Nat.find_min' h (by rw [rises_last hAB]; exact hv.2),Nat.find_spec h,?_⟩
  have h0 : 0 ≤ ((B : ℝ) - A) / 2^m := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find h) with k | k
  · rw [k, rises_zero]
    have : (A:ℝ) ≤ v := NNReal.coe_le_coe.mpr hv.1
    linarith
  · have h1 := Nat.find_min h (show (Nat.find h).pred < Nat.find h by omega)
    have h2 : (rises A B m (Nat.find h).pred : ℝ) < v := NNReal.coe_lt_coe.mpr (not_le.mp h1)
    have h3 := grid_step hAB m (Nat.find h).pred
    rw [k]
    rw [rises_coe] at h2 ⊢
    simp only [Nat.succ_eq_add_one] at *
    linarith

/-- The deficit is large on some end piece of an interval of length at most 1. -/
theorem unit_deficit (i : ℤ) (hAB : A ≤ B) (hl : (B:ℝ) - A ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    X.law {ω | ∃ v ∈ Icc A B, sNoise X ω i B - sNoise X ω i v < -c ∨
        sNoise X ω i v - sNoise X ω i A < -c} ≤ ENNReal.ofReal (2 * Real.exp (-(c^2/2))) := by
  have hN := (stickyBridge S X).1
  have hm (t : Time) : Measurable fun ω => sNoise X ω i t := hN.measurable.eval.eval
  -- one refining family of grids
  have one (g : ℕ → Time) (f : ℕ → S → ℝ) (M : ℕ) (hf : ∀ j, Measurable (f j))
      (hi : iIndepFun f X.law) (len : ℕ → ℝ) (h0 : ∀ j, 0 ≤ len j)
      (hs : ∑ j ∈ Finset.range M, len j ≤ 1)
      (he : ∀ j, (∫⁻ ω, ENNReal.ofReal (Real.exp (c * f j ω)) ∂X.law) ≤
        ENNReal.ofReal (Real.exp (c^2/2 * len j))) :
      X.law {ω | ∃ j ≤ M, c ≤ ∑ k ∈ Finset.range j, f k ω} ≤
        ENNReal.ofReal (Real.exp (-(c^2/2))) := by
    have k := maximal_sum (X := fun j ω => c * f j ω) (fun j => (hf j).const_mul c)
      (hi.comp (fun _ x => c * x) fun _ => measurable_id.const_mul c)
      (fun j => mul_nonneg (by positivity) (h0 j)) he (c*c) M
    refine (measure_mono ?_).trans (k.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
    · rintro ω ⟨j,hj,h⟩
      exact ⟨j,hj,by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h hc⟩
    · rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ c^2/2 by positivity)]
  let D : ℕ → Set S := fun m => {ω | ∃ j ≤ 2^m,
    sNoise X ω i B - sNoise X ω i (halves A B m j) ≤ -c}
  let U : ℕ → Set S := fun m => {ω | ∃ j ≤ 2^m,
    sNoise X ω i (rises A B m j) - sNoise X ω i A ≤ -c}
  have hD (m) : X.law (D m) ≤ ENNReal.ofReal (Real.exp (-(c^2/2))) := by
    let g := halves A B m
    have hg : Antitone g := grid_anti A B m
    refine (measure_mono ?_).trans (one g
      (fun j ω => sNoise X ω i (g (j+1)) - sNoise X ω i (g j)) (2^m)
      (fun j => (hm _).sub (hm _)) ?_ (fun j => (g j : ℝ) - g (j+1))
      (fun j => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hg j.le_succ))) ?_
      fun j => deficit_exp X i (hg j.le_succ) hc)
    · rintro ω ⟨j,hj,h⟩
      refine ⟨j,hj,?_⟩
      rw [Finset.sum_range_sub fun j => sNoise X ω i (g j)]
      simp only [g, grid_zero]
      linarith
    · have h := (antitone_increments (hN.increments i) hg).comp (fun _ x => -x)
        fun _ => measurable_neg
      exact h.congr fun j => ae_of_all _ fun ω => by simp
    · rw [Finset.sum_range_sub' fun j => (g j : ℝ)]
      simp only [g, grid_zero, grid_last hAB]
      exact hl
  have hU (m) : X.law (U m) ≤ ENNReal.ofReal (Real.exp (-(c^2/2))) := by
    let g := rises A B m
    have hg : Monotone g := rises_mono A B m
    refine (measure_mono ?_).trans (one g
      (fun j ω => sNoise X ω i (g j) - sNoise X ω i (g (j+1))) (2^m)
      (fun j => (hm _).sub (hm _)) ?_ (fun j => (g (j+1) : ℝ) - g j)
      (fun j => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hg j.le_succ))) ?_
      fun j => deficit_exp X i (hg j.le_succ) hc)
    · rintro ω ⟨j,hj,h⟩
      refine ⟨j,hj,?_⟩
      rw [Finset.sum_range_sub' fun j => sNoise X ω i (g j)]
      simp only [g, rises_zero]
      linarith
    · have h := ((hN.increments i).nat hg).comp (fun _ x => -x) fun _ => measurable_neg
      exact h.congr fun j => ae_of_all _ fun ω => by simp
    · rw [Finset.sum_range_sub fun j => (g j : ℝ)]
      simp only [g, rises_zero, rises_last hAB]
      exact hl
  refine le_trans (measure_mono_ae ?_) ((measure_union_le {ω | ∀ᶠ m in atTop, ω ∈ D m}
    {ω | ∀ᶠ m in atTop, ω ∈ U m}).trans ((add_le_add (eventually_prob hD)
      (eventually_prob hU)).trans_eq ?_))
  · filter_upwards [hN.cadlag] with ω hw
    rintro ⟨v,hv,h | h⟩
    · left
      have hf : IsCadlag fun t => sNoise X ω i B - sNoise X ω i t :=
        (hw i).continuous_comp (g := fun x : ℝ => sNoise X ω i B - x) (by fun_prop)
      exact cadlag_grid hf h fun m => grid_near hAB m hv
    · right
      have hf : IsCadlag fun t => sNoise X ω i t - sNoise X ω i A :=
        (hw i).continuous_comp (g := fun x : ℝ => x - sNoise X ω i A) (by fun_prop)
      exact cadlag_grid hf h fun m => rises_near hAB m hv
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end TetrominoDeposition.Mix
