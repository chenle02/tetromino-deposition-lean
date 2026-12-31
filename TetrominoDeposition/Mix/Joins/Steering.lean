/-
Le Chen. Proof of L:mix-joins (E:mix-46): a path that follows a moving
target, with constants common to all fractions. The walk of the fixed-fraction proof is used
with the rule of `Reader`, in the physical units of the clocks. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.Reader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-! ### The walk -/

section Walk

variable {F : Bool → Catalogue × ℝ → ℤ × ℤ} {y : ℕ → ℝ} {x₀ : ℤ} {g : ℕ → Time}

/-- The sites do not depend on the level of the reward. -/
lemma walk_site (L L' : ℝ) (k : ℕ) (w : Catalogue × (ℕ → ℝ)) :
    (walk F y x₀ L g k w).1 = (walk F y x₀ L' g k w).1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk, ih]

lemma cut_cut {a b : Time} (h : b ≤ a) {z : Catalogue} (hz : ∀ i, Monotone (z.1 i)) :
    atCut b (atCut a z) = atCut b z := by
  obtain ⟨n, m⟩ := z
  simp only [atCut, stopped]
  refine Prod.ext ?_ ?_
  · funext i t
    simp only [min_eq_left ((min_le_right t b).trans h)]
  · funext p
    simp only [min_eq_left h]
    by_cases hp : p.2 < n p.1 b
    · simp only [hp, ite_true, hp.trans_le (hz p.1 h)]
    · simp only [hp, ite_false]

/-- The walk reads the record up to a only, when all its intervals lie below a. -/
lemma walk_cut {l a : Time} (hF : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {L : ℝ} {z : Catalogue} (hz : ∀ i, Monotone (z.1 i)) (u : ℕ → ℝ) :
    ∀ k, (∀ j < k, g j + l ≤ a) → walk F y x₀ L g k (atCut a z, u) = walk F y x₀ L g k (z, u) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have e := ih fun j hj => h j (hj.trans k.lt_succ_self)
    have e1 (p : ℤ) : stepOut F y g k p (atCut a z) (u k) = stepOut F y g k p z (u k) := by
      unfold stepOut
      rw [← interval_reads_cut (hF _) rfl p z (u k),
        ← interval_reads_cut (hF _) rfl p (atCut a z) (u k), cut_cut (h k k.lt_succ_self) hz]
    simp only [walk, e, e1]

lemma walk_cost {L : ℝ} (m : ℕ) (w : Catalogue × (ℕ → ℝ)) : (walk F y x₀ L g m w).2 =
    ∑ j ∈ Finset.range m,
      max 0 (L - (stepOut F y g j (walk F y x₀ L g j w).1 w.1 (w.2 j)).2) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

end Walk

/-! ### One step -/

section Step

variable {α : unitInterval} {c C s A : ℝ} {F : Bool → Catalogue × ℝ → ℤ × ℤ}
  {S : Type v} [MeasurableSpace S] {X : Diagram S} {U : S → ℝ}

/-- The path of a step exists for the record of any interval, seen from any site. -/
lemma step_route_ae (hF : StepRule.{v} α c C s A F) (hX : X.α = α) (hA : IsScale X s A)
    (hUm : Measurable U) (hU : HasLaw U unif X.law)
    (hI : IndepFun (fun ω => (X.N ω, X.B ω)) U X.law) (p : ℤ) (a : Time) :
    ∀ᵐ ω ∂X.law, (resumeAt a (shiftCat p (record X.N X.B ω)), U ω) ∈
      routeSet F (s / (α:ℝ)).toNNReal := by
  have hG := routeSet_meas hF.meas (s / (α:ℝ)).toNNReal
  have base : ∀ᵐ ω ∂X.law, (record X.N X.B ω, U ω) ∈ routeSet F (s / (α:ℝ)).toNNReal := by
    filter_upwards [(hF.law S X U hX hA hU hI).1, search_event X.clocks.1] with ω hω hg τ
    have h := hω τ
    rw [Diagram.physical, hX] at h
    exact (probe_iff hg.1).mpr ⟨_, ((passage_coe hg.1 zero_le).1 h).1, le_rfl⟩
  have hlaw := data_law X.clocks hUm hI p a
  rw [ae_iff] at base ⊢
  have e := hlaw.measure_mem_eq hG.compl
  exact e.trans base

/-- The two moments of a step. -/
lemma step_moments (hF : StepRule.{v} α c C s A F) (hc : 0 < c) (hX : X.α = α)
    (hA : IsScale X s A) (hUm : Measurable U) (hU : HasLaw U unif X.law)
    (hI : IndepFun (fun ω => (X.N ω, X.B ω)) U X.law) (τ : Bool) :
    (Integrable (fun ω => ((F τ (record X.N X.B ω, U ω)).1 : ℝ)) X.law ∧
      c * A ^ 2 ≤ (if τ then (1:ℝ) else -1) *
        ∫ ω, ((F τ (record X.N X.B ω, U ω)).1 : ℝ) ∂X.law ∧
      Integrable (fun ω => Real.exp (c * (|((F τ (record X.N X.B ω, U ω)).1 : ℝ)| / A ^ 2)))
        X.law ∧
      ∫ ω, Real.exp (c * (|((F τ (record X.N X.B ω, U ω)).1 : ℝ)| / A ^ 2)) ∂X.law ≤ C) ∧
    (Integrable (fun ω => Real.exp (c / (A / X.d) * max 0 ((s * X.speed 0 + X.drift * s) / X.d -
        ((F τ (record X.N X.B ω, U ω)).2 : ℝ)))) X.law ∧
      ∫ ω, Real.exp (c / (A / X.d) * max 0 ((s * X.speed 0 + X.drift * s) / X.d -
        ((F τ (record X.N X.B ω, U ω)).2 : ℝ))) ∂X.law ≤ C) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  obtain ⟨h1, h2, h3, h4⟩ := (hF.law S X U hX hA hU hI).2 τ
  have m : Measurable fun ω => F τ (record X.N X.B ω, U ω) :=
    (hF.meas τ).comp ((record_meas X.clocks).prodMk hUm)
  have k := dir_moments (P := X.law) (pow_pos hA0 2) (div_pos hA0 X.d_pos) hc.le
    ((measurable_of_countable fun o : ℤ × ℤ => (o.1 : ℝ)).comp m).aestronglyMeasurable
    ((measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp m).aestronglyMeasurable h3 h4
  exact ⟨⟨h1, h2, k.1⟩, k.2⟩

end Step

lemma of_lintegral {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (h0 : ∀ ω, 0 ≤ f ω) (hB : 0 ≤ B)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal B) : Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B := by
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf]
    exact ENNReal.toReal_le_of_le_ofReal hB h

/-- The bounds of the walk over m intervals, for measurable coins. -/
lemma walk_bounds {α : unitInterval} {c C l A : ℝ} {F : Bool → Catalogue × ℝ → ℤ × ℤ}
    (hF : StepRule.{v} α c C l A F) (hc : 0 < c) (hC : 1 ≤ C) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam ≤ c / 2) (hl2 : lam ≤ c * c ^ 2 / (64 * (Real.exp (c ^ 2 / 2) * C)))
    (hl3 : c * lam ≤ 1) {m : ℕ} {y : ℕ → ℝ} {x₀ : ℤ}
    (hy : ∀ j < m, |y (j+1) - y j| ≤ c * A ^ 2 / 2)
    {S : Type v} [MeasurableSpace S] {X : Diagram S} {U : ℕ → S → ℝ} (hX : X.α = α)
    (hA : IsScale X l A) (hUm : ∀ j, Measurable (U j)) (hU : ∀ j, HasLaw (U j) unif X.law)
    (hUi : iIndepFun U X.law) (hI : IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law) :
    let L := (l * X.speed 0 + X.drift * l) / X.d
    let W := fun ω => walk F y x₀ L (sched 0 m (l / (α:ℝ)).toNNReal) m
      (record X.N X.B ω, fun i => U i ω)
    (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (|y m - ((W ω).1 : ℝ)| / A ^ 2))) ∂X.law ≤
      ENNReal.ofReal (Real.exp (c ^ 2 / 2) * C / (c * lam / 4) +
        Real.exp (-(c * lam / 4 * m) + lam * |(x₀:ℝ) - y 0| / A ^ 2))) ∧
    ∀ T : ℝ, X.law.real {ω | T ≤ (W ω).2} ≤ C ^ m * Real.exp (-(c / (A / X.d) * T)) := by
  intro L W
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hcut : ∀ τ x x' θ, atCut (l / (α:ℝ)).toNNReal x = atCut (l / (α:ℝ)).toNNReal x' →
    F τ (x, θ) = F τ (x', θ) := hF.cut
  have hIk (k : ℕ) : IndepFun (fun ω => (X.N ω, X.B ω)) (U k) X.law :=
    hI.comp measurable_id (measurable_pi_apply k)
  have mom := fun k τ => step_moments hF hc hX hA (hUm k) (hU k) (hIk k) τ
  set δ := c * lam / 4
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by simp only [δ]; linarith
  refine ⟨?_, fun T => ?_⟩
  · refine (follow_walk (s := 0) X.clocks hF.meas hcut hUm hUi hI (pow_pos hA0 2) hc
      (fun k τ => (mom k τ).1) hy hl0 hl1 hl2).trans ?_
    have e1 : 1 - ENNReal.ofReal (1 - δ) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    rw [e1, ← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by
        exact pow_nonneg (by linarith) m), ← ENNReal.ofReal_add (mul_nonneg
        (pow_nonneg (by linarith) m) (Real.exp_pos _).le) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : (1 - δ) ^ m ≤ Real.exp (-(δ * m)) := by
      have : (1 - δ) ^ m ≤ Real.exp (-δ) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) m
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [Real.exp_add, add_comm, ← div_eq_mul_inv, abs_sub_comm (x₀:ℝ), mul_div_assoc lam]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le)
  · have h := cost_walk (s := 0) (y := y) (x₀ := x₀) (m := m) X.clocks hF.meas hcut hUm hUi hI
      (div_pos hc (div_pos hA0 X.d_pos)) (fun k τ => (mom k τ).2) T
    rw [← ENNReal.ofReal_pow hC0.le, ← ENNReal.ofReal_mul (by positivity)] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The steps of the walk are best paths of the clocks. -/
lemma walk_scores {α : unitInterval} {c C l A : ℝ} {F : Bool → Catalogue × ℝ → ℤ × ℤ}
    (hF : StepRule.{v} α c C l A F) (hl : 0 ≤ l) {m : ℕ} {y : ℕ → ℝ} {x₀ : ℤ} (L : ℝ)
    {S : Type v} [MeasurableSpace S] {X : Diagram S} {U : ℕ → S → ℝ} (hX : X.α = α)
    (hA : IsScale X l A) (hUm : ∀ j, Measurable (U j)) (hU : ∀ j, HasLaw (U j) unif X.law)
    (hI : IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law) :
    let g := sched 0 m (l / (α:ℝ)).toNNReal
    let W := fun j ω => walk F y x₀ L g j (record X.N X.B ω, fun i => U i ω)
    ∀ᵐ ω ∂X.law, ∀ j < m, X.HasScore ((m - (j+1)) * l) l 0 (W (j+1) ω).1 (W j ω).1 ω
      (X.d * (stepOut F y g j (W j ω).1 (record X.N X.B ω) (U j ω)).2 - X.drift * l) := by
  intro g W
  have h1 : ∀ᵐ ω ∂X.law, ∀ (j : ℕ) (p : ℤ),
      (resumeAt (g j) (shiftCat p (record X.N X.B ω)), U j ω) ∈
        routeSet F (l / (α:ℝ)).toNNReal :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun p => step_route_ae hF hX hA (hUm j) (hU j)
      (hI.comp measurable_id (measurable_pi_apply j)) p (g j)
  have h2 : ∀ᵐ ω ∂X.law, ∀ p, good (shift p (X.N ω)) :=
    ae_all_iff.2 fun p => (depth_and_good (shifted_inputs X.clocks p).1).2
  filter_upwards [h1, h2, search_event X.clocks.1] with ω hr hs hn j hj
  subst hX
  have hj' : ((m - 1 - j : ℕ) : ℝ) = (m:ℝ) - (j+1) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have ha : 0 ≤ ((m:ℝ) - (j+1)) * l := by rw [← hj']; positivity
  have eg : X.physical (((m:ℝ) - (j+1)) * l) = g j := by
    rw [← hj']
    refine NNReal.eq ?_
    simp only [g, sched, Diagram.physical, zero_add, NNReal.coe_mul, NNReal.coe_natCast]
    rw [Real.coe_toNNReal _ (by have := X.pos; positivity),
      Real.coe_toNNReal _ (by have := X.pos; positivity), mul_div_assoc]
  have eh : X.physical (((m:ℝ) - (j+1)) * l + l) = g j + (l / (X.α:ℝ)).toNNReal := by
    rw [← eg, Diagram.physical, Diagram.physical, add_div,
      Real.toNNReal_add (div_nonneg ha X.pos.le) (div_nonneg hl X.pos.le)]
  refine ⟨(stepOut F y g j (W j ω).1 (record X.N X.B ω) (U j ω)).2, ?_, by ring⟩
  rw [X.slab_start, X.slab_finish ha hl, eg, eh]
  exact step_passage hF hn.1 (hs _) (g j) (U j ω) _ (hr j (W j ω).1)

/-- **L:mix-joins**, E:mix-46. -/
theorem uniformSteering (h : UniformDirections.{v}) : UniformSteering.{v} := by
  obtain ⟨c, C, s₀, hc, hC, hs₀, h⟩ := step_rule h
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set K := Real.exp (c ^ 2 / 2) * C
  have hK : 0 < K := by positivity
  set lam := min (min (c / 2) (c * c ^ 2 / (64 * K))) (1 / c)
  have hl0 : 0 < lam := by simp only [lam]; positivity
  have hl1 : lam ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hl2 : lam ≤ c * c ^ 2 / (64 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hl3 : c * lam ≤ 1 := by
    have : lam ≤ 1 / c := min_le_right _ _
    rwa [le_div_iff₀' hc] at this
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  set H := 1 + K / (c * lam / 4) + (1 + Real.log C) / c
  have hKd : 0 ≤ K / (c * lam / 4) := by positivity
  have hLd : 0 ≤ (1 + Real.log C) / c := by positivity
  refine ⟨c, lam, c * lam / 4, H, s₀, hc, hl0, by positivity, by simp only [H]; linarith, hs₀,
    fun α hα l A m y x₀ hl hy => ?_⟩
  obtain ⟨F, hF⟩ := h α hα l A hl
  have hl' : 0 ≤ l := by linarith
  set a := (m * l / (α:ℝ)).toNNReal
  set g := sched 0 m (l / (α:ℝ)).toNNReal
  have hga (j : ℕ) (hj : j < m) : g j + (l / (α:ℝ)).toNNReal ≤ a := by
    have e : a = (m:ℝ).toNNReal * (l / (α:ℝ)).toNNReal := by
      rw [← Real.toNNReal_mul (Nat.cast_nonneg m), ← mul_div_assoc]
    rw [e, Real.toNNReal_natCast]
    calc g j + (l / (α:ℝ)).toNNReal = ((m - 1 - j + 1 : ℕ) : Time) * (l / (α:ℝ)).toNNReal := by
          simp only [g, sched]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) zero_le
  refine ⟨fun j w => (walk F y x₀ 0 g (min j m) (atCut a w.1, w.2)).1, fun j =>
    (walk_meas hF.meas _).fst.comp (((atCut_meas a).comp measurable_fst).prodMk measurable_snd),
    fun j x x' θ hx => by simp only [a, hx], ?_⟩
  intro S _ X U hX hA hU hUi hI Z
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hd := X.d_pos
  -- measurable coins
  set V : ℕ → S → ℝ := fun j => (hU j).aemeasurable.mk (U j)
  have hVm (j : ℕ) : Measurable (V j) := (hU j).aemeasurable.measurable_mk
  have hUV : ∀ᵐ ω ∂X.law, ∀ j, U j ω = V j ω := ae_all_iff.2 fun j => (hU j).aemeasurable.ae_eq_mk
  have hV (j : ℕ) : HasLaw (V j) unif X.law :=
    (hU j).congr (hU j).aemeasurable.ae_eq_mk.symm
  have hVi : iIndepFun V X.law := hUi.congr fun j => (hU j).aemeasurable.ae_eq_mk
  have hIV : IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => V j ω) X.law :=
    hI.congr EventuallyEq.rfl (hUV.mono fun ω h => funext h)
  set L := (l * X.speed 0 + X.drift * l) / X.d
  set W := fun j ω => walk F y x₀ L g j (record X.N X.B ω, fun i => V i ω)
  have mono : ∀ᵐ ω ∂X.law, ∀ i, Monotone ((record X.N X.B ω).1 i) :=
    X.clocks.1.2.1.mono fun ω hω i => (hω i).2.1
  have hZ : ∀ᵐ ω ∂X.law, ∀ j ≤ m, Z j ω = (W j ω).1 := by
    filter_upwards [hUV, mono] with ω h1 h2 j hj
    have e : (fun i => U i ω) = fun i => V i ω := funext h1
    simp only [Z, W, min_eq_left hj, e]
    rw [show ((X.N ω, marks (X.B ω)) : Catalogue) = record X.N X.B ω from rfl,
      walk_cut hF.cut h2 _ j fun i hi => hga i (hi.trans_le hj)]
    exact walk_site _ _ _ _
  obtain ⟨hmom, hcost⟩ := walk_bounds hF hc hC hl0 hl1 hl2 hl3 (x₀ := x₀) hy hX hA hVm hV hVi hIV
  refine ⟨hZ.mono fun ω h => h 0 m.zero_le, ⟨fun j ω =>
    X.d * (stepOut F y g j (W j ω).1 (record X.N X.B ω) (V j ω)).2 - X.drift * l, ?_, ?_⟩, ?_⟩
  · filter_upwards [hZ, walk_scores hF hl' (m := m) (y := y) (x₀ := x₀) L hX hA hVm hV hIV]
      with ω h1 h2 j hj
    rw [h1 j hj.le, h1 (j+1) hj]
    exact h2 j hj
  · have e (ω : S) : ∑ j ∈ Finset.range m, max 0 (l * X.speed 0 -
        (X.d * (stepOut F y g j (W j ω).1 (record X.N X.B ω) (V j ω)).2 - X.drift * l)) =
        X.d * (W m ω).2 := by
      simp only [W]
      rw [walk_cost, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
      congr 1
      simp only [L]
      field_simp
      ring
    refine (measureReal_mono ?_).trans ((hcost (H * m * A / X.d)).trans ?_)
    · intro ω hω
      rw [mem_ofPred_eq, e] at hω
      rw [mem_ofPred_eq, div_le_iff₀' hd]
      exact hω.le
    · have e1 : c / (A / X.d) * (H * m * A / X.d) = c * H * m := by field_simp
      rw [e1]
      have e2 : C ^ m = Real.exp (m * Real.log C) := by
        rw [Real.exp_natCast_mul, Real.exp_log hC0]
      rw [e2, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e3 : 1 + Real.log C ≤ c * H := by
        have : c * ((1 + Real.log C) / c) = 1 + Real.log C := by field_simp
        simp only [H]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e3 (Nat.cast_nonneg (α := ℝ) m)]
  · intro E
    have hE : E =ᵐ[X.law] fun ω => Real.exp (lam * (|y m - ((W m ω).1 : ℝ)| / A ^ 2)) :=
      hZ.mono fun ω h => by simp only [E, h m le_rfl]; rw [abs_sub_comm, mul_div_assoc]
    have hWm : Measurable (W m) :=
      (walk_meas hF.meas m).comp ((record_meas X.clocks).prodMk (Measurable.of_eval hVm))
    have k := of_lintegral (μ := X.law)
      ((measurable_of_countable fun p : ℤ => Real.exp (lam * (|y m - (p:ℝ)| / A ^ 2))).comp
        hWm.fst).aestronglyMeasurable (fun ω => (Real.exp_pos _).le) (by positivity) hmom
    refine ⟨k.1.congr hE.symm, (integral_congr_ae hE).trans_le (k.2.trans ?_)⟩
    simp only [H]
    linarith

end TetrominoDeposition.Mix.Joins
