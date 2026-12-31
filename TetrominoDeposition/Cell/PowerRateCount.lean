/-
Le Chen. A Poisson count is rarely below half its mean: the lower tail by the change of rate
from r to 2r. The number of launches of a clock field in a proper region is Poisson with mean
the size of the region. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical

/-- A Poisson count of mean 2r is at most r with probability at most
exp(−r/4). -/
lemma poisson_low (r : Time) :
    poissonMeasure (r + r) {c : ℕ | (c : ℝ) ≤ r} ≤ ENNReal.ofReal (Real.exp (-((r : ℝ) / 4))) := by
  have t := tilt 1 r 1 (Or.inl le_rfl) {c : ℕ | (c : ℝ) ≤ r}
  simp only [one_mul, Nat.cast_one] at t
  rw [← t]
  have hl : Real.log 2 ≤ 3 / 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    linarith
  calc ∫⁻ c, weight 1 r 1 c * {c : ℕ | (c : ℝ) ≤ r}.indicator 1 c ∂(poissonMeasure r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-((r : ℝ) / 4))) ∂(poissonMeasure r) := by
        refine lintegral_mono fun c => ?_
        by_cases hc : (c : ℝ) ≤ r
        · have hi : {c : ℕ | (c : ℝ) ≤ r}.indicator (1 : ℕ → ℝ≥0∞) c = 1 :=
            Set.indicator_of_mem (show c ∈ {c : ℕ | (c : ℝ) ≤ r} from hc) _
          rw [hi, mul_one, weight]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ((1 : ℝ) + ((1 : Time) : ℝ)) ^ (1 * c) = Real.exp (Real.log 2 * c) := by
            rw [one_mul, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
            norm_num
          rw [h2, ← Real.exp_add, Real.exp_le_exp]
          have hr : (0 : ℝ) ≤ r := r.2
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hc (Real.log_nonneg one_le_two),
            mul_le_mul_of_nonneg_right hl hr]
        · have hi : {c : ℕ | (c : ℝ) ≤ r}.indicator (1 : ℕ → ℝ≥0∞) c = 0 :=
            Set.indicator_of_notMem (show c ∉ {c : ℕ | (c : ℝ) ≤ r} from hc) _
          rw [hi, mul_zero]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp (-((r : ℝ) / 4))) := by
        rw [lintegral_const, measure_univ, mul_one]

lemma poisson_zero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [poissonMeasure_singleton]
  cases k <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma law_zero : HasLaw (fun _ : Ω => (0 : ℕ)) (poissonMeasure 0) P :=
  ⟨aemeasurable_const, by rw [poisson_zero, Measure.map_const, measure_univ, one_smul]⟩

/-- A finite sum of independent Poisson counts is Poisson. -/
lemma poisson_sum {ι : Type*} {W : ι → Ω → ℕ} (hW : iIndepFun W P)
    (mW : ∀ q, Measurable (W q)) {r : ι → Time}
    (lW : ∀ q, HasLaw (W q) (poissonMeasure (r q)) P) (S : Finset ι) :
    HasLaw (∑ q ∈ S, W q) (poissonMeasure (∑ q ∈ S, r q)) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact law_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm, add_comm (r a)]
    exact (hW.indepFun_finsetSum_of_notMem mW ha).hasLaw_add_poissonMeasure ih (lW a)

variable {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The number of launches in a proper region is Poisson with mean its size. -/
lemma count_law (h : MarkedClocks α P N B) {O : Finset Observation} (hO : Proper O) :
    ∃ ρ : Time, (ρ : ℝ) = size α O ∧
      HasLaw (fun ω => count O (clocksOf N B ω)) (poissonMeasure ρ) P := by
  classical
  obtain ⟨t, -, ht, hE⟩ := schedule (O.image (·.2.1) ∪ O.image (·.2.2))
  obtain ⟨K, hg⟩ := onGrid_exists ht hO fun o ho =>
    ⟨hE ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ho)⟩,
      hE ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho)⟩⟩
  obtain ⟨U, hU⟩ : ∃ U, U = O.image (·.1) ×ˢ Finset.range K := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Tag × ℕ → Time, r = fun q =>
    cover t O q * (intensity α q.1.2 * (t (q.2 + 1) - t q.2)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Tag × ℕ → Ω → ℕ, W = fun q ω =>
    cover t O q * cells t (clocksOf N B ω) q := ⟨_, rfl⟩
  refine ⟨∑ q ∈ U, r q, ?_, ?_⟩
  · rw [size_cells α ht hg, hU, hr]
    push_cast
    rfl
  · have τm : ∀ p : Tag, Monotone ((fun _ => t : Tag → ℕ → Time) p) := fun _ => ht
    have ind : iIndepFun W P := by
      rw [hW]
      exact (bins_indep h τm).comp (fun q c => cover t O q * c) fun _ => Measurable.of_discrete
    have mW : ∀ q, Measurable (W q) := by
      intro q
      rw [hW]
      exact (Measurable.of_discrete (f := fun c : ℕ => cover t O q * c)).comp
        (bins_eval h (fun _ => t) q)
    have lW : ∀ q, HasLaw (W q) (poissonMeasure (r q)) P := by
      intro q
      rcases cover_le hO (t := t) q with hc | hz
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
        · have e1 : W q = fun _ => 0 := by rw [hW]; funext ω; simp [h0]
          have e2 : r q = 0 := by rw [hr]; simp [h0]
          rw [e1, e2]
          exact law_zero
        · have e1 : W q = fun ω => bins (fun _ => t) (clocksOf N B ω) q := by
            rw [hW]; funext ω; simp [h1, bins, cells]
          have e2 : r q = intensity α q.1.2 * (t (q.2 + 1) - t q.2) := by rw [hr]; simp [h1]
          rw [e1, e2]
          exact bins_law h τm q
      · have e1 : W q = fun _ => 0 := by rw [hW]; funext ω; simp [cells_zero ht hz]
        have e2 : r q = 0 := by rw [hr]; simp [hz]
        rw [e1, e2]
        exact law_zero
    refine (poisson_sum ind mW lW U).congr ?_
    filter_upwards [field_paths h] with ω hω
    rw [count_cells ht hg fun p => (hω p).2, Finset.sum_apply, hU, hW]

lemma OnGrid.mono {t : ℕ → Time} {O : Finset Observation} {K K' : ℕ} (hg : OnGrid t O K)
    (h : K ≤ K') : OnGrid t O K' := fun o ho =>
  let ⟨a, b, hab, hb, e⟩ := hg o ho
  ⟨a, b, hab, hb.trans h, e⟩

/-- Every time of every box of O' lies in a box of O at the same tag. -/
def Covered (O O' : Finset Observation) : Prop :=
  ∀ o' ∈ O', ∀ u : Time, o'.2.1 < u → u ≤ o'.2.2 → ∃ o ∈ O, o.1 = o'.1 ∧ o.2.1 < u ∧ u ≤ o.2.2

/-- The added launches in a proper region inside the boxes: Poisson with mean
lam times the size of the region. -/
lemma added_count_law (h : MarkedClocks α P N B) (lam : Time) {O O' : Finset Observation}
    (hO : Proper O) (hO' : Proper O')
    (cov : Covered O O') :
    ∃ ρ : Time, (ρ : ℝ) = lam * size α O' ∧
      HasLaw (fun ω => count O' (added lam O (clocksOf N B ω))) (poissonMeasure ρ) P := by
  classical
  obtain ⟨t, -, ht, hE⟩ := schedule ((O ∪ O').image (·.2.1) ∪ (O ∪ O').image (·.2.2))
  have ends : ∀ o ∈ O ∪ O', (∃ a, t a = o.2.1) ∧ ∃ b, t b = o.2.2 := fun o ho =>
    ⟨hE ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ho)⟩,
      hE ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho)⟩⟩
  obtain ⟨K1, hg1⟩ := onGrid_exists ht hO fun o ho => ends o (Finset.mem_union_left _ ho)
  obtain ⟨K2, hg2⟩ := onGrid_exists ht hO' fun o ho => ends o (Finset.mem_union_right _ ho)
  obtain ⟨K, hK⟩ : ∃ K, K = max K1 K2 := ⟨_, rfl⟩
  have hg : OnGrid t O K := hg1.mono (hK ▸ le_max_left _ _)
  have hg' : OnGrid t O' K := hg2.mono (hK ▸ le_max_right _ _)
  obtain ⟨τ, hτ⟩ : ∃ τ : Tag → ℕ → Time, τ = fun p k => lam * elapsed O p (t k) := ⟨_, rfl⟩
  have τm : ∀ p, Monotone (τ p) := by
    intro p a b hab
    rw [hτ]
    exact mul_le_mul_right (elapsed_mono hO p (ht hab)) lam
  have step : ∀ p k, τ p (k + 1) - τ p k = lam * (cover t O (p, k) * (t (k + 1) - t k)) := by
    intro p k
    rw [hτ]
    simp only
    rw [elapsed_step ht hg, mul_add, add_tsub_cancel_left]
  obtain ⟨U, hU⟩ : ∃ U, U = O'.image (·.1) ×ˢ Finset.range K := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Tag × ℕ → Time, r = fun q =>
    cover t O' q * (intensity α q.1.2 * (τ q.1 (q.2 + 1) - τ q.1 q.2)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Tag × ℕ → Ω → ℕ, W = fun q ω =>
    cover t O' q * bins τ (clocksOf N B ω) q := ⟨_, rfl⟩
  have key : ∀ q, r q = lam * (cover t O' q * (intensity α q.1.2 * (t (q.2 + 1) - t q.2))) := by
    intro q
    rw [hr]
    simp only
    rw [step]
    by_cases hz : t (q.2 + 1) - t q.2 = 0
    · rw [hz]
      simp
    have hlt : t q.2 < t (q.2 + 1) := tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hz)
    by_cases c0 : cover t O' q = 0
    · simp [c0]
    have c1 : 1 ≤ cover t O q := by
      obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero c0)
      rw [Finset.mem_filter] at ho'
      obtain ⟨o, ho, e, l1, l2⟩ := cov o' ho'.1 (t (q.2 + 1))
        (lt_of_le_of_lt ho'.2.2.1 hlt) ho'.2.2.2
      obtain ⟨a, b, -, -, ha, -⟩ := hg o ho
      have la : a < q.2 + 1 := ht.reflect_lt (ha ▸ l1)
      exact Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr
        ⟨ho, e.trans ho'.2.1, ha ▸ ht (Nat.lt_succ_iff.mp la), l2⟩⟩
    rcases cover_le hO (t := t) q with hc | hz'
    · rw [le_antisymm hc c1]
      push_cast
      ring
    · exact absurd hz' hz
  refine ⟨∑ q ∈ U, r q, ?_, ?_⟩
  · rw [size_cells α ht hg', Finset.mul_sum, NNReal.coe_sum, hU]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [key q]
    push_cast
    ring
  · have ind : iIndepFun W P := by
      rw [hW]
      exact (bins_indep h τm).comp (fun q c => cover t O' q * c) fun _ => Measurable.of_discrete
    have mW : ∀ q, Measurable (W q) := by
      intro q
      rw [hW]
      exact (Measurable.of_discrete (f := fun c : ℕ => cover t O' q * c)).comp (bins_eval h τ q)
    have lW : ∀ q, HasLaw (W q) (poissonMeasure (r q)) P := by
      intro q
      rcases cover_le hO' (t := t) q with hc | hz
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
        · have e1 : W q = fun _ => 0 := by rw [hW]; funext ω; simp [h0]
          have e2 : r q = 0 := by rw [key]; simp [h0]
          rw [e1, e2]
          exact law_zero
        · have e1 : W q = fun ω => bins τ (clocksOf N B ω) q := by
            rw [hW]; funext ω; simp [h1]
          have e2 : r q = intensity α q.1.2 * (τ q.1 (q.2 + 1) - τ q.1 q.2) := by
            rw [hr]; simp [h1]
          rw [e1, e2]
          exact bins_law h τm q
      · have eτ : τ q.1 (q.2 + 1) = τ q.1 q.2 := by
          refine le_antisymm (tsub_eq_zero_iff_le.mp ?_) (τm q.1 q.2.le_succ)
          rw [step, hz]
          simp
        have e1 : W q = fun _ => 0 := by
          rw [hW]; funext ω; simp [bins, increments, eτ]
        have e2 : r q = 0 := by rw [key]; simp [hz]
        rw [e1, e2]
        exact law_zero
    refine (poisson_sum ind mW lW U).congr ?_
    filter_upwards [field_paths h] with ω hω
    have ma : ∀ p, Monotone (added lam O (clocksOf N B ω) p) := fun p a b hab =>
      (hω p).2 (mul_le_mul_right (elapsed_mono hO p hab) lam)
    rw [count_cells ht hg' ma, Finset.sum_apply, hU, hW, hτ]
    rfl

/-- The added launches in such a region are rarely fewer than half their mean. -/
lemma added_count_low (h : MarkedClocks α P N B) (lam : Time) {O O' : Finset Observation}
    (hO : Proper O) (hO' : Proper O')
    (cov : Covered O O') :
    P {ω | (count O' (added lam O (clocksOf N B ω)) : ℝ) ≤ lam * size α O' / 2} ≤
      ENNReal.ofReal (Real.exp (-((lam : ℝ) * size α O' / 8))) := by
  obtain ⟨ρ, hρ, hl⟩ := added_count_law h lam hO hO' cov
  have e : P {ω | (count O' (added lam O (clocksOf N B ω)) : ℝ) ≤ lam * size α O' / 2} =
      poissonMeasure (ρ / 2 + ρ / 2) {c : ℕ | (c : ℝ) ≤ (ρ / 2 : Time)} := by
    rw [add_halves, ← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable .of_discrete]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← hρ]
    push_cast
    rfl
  rw [e]
  refine (poisson_low (ρ / 2)).trans_eq ?_
  rw [← hρ]
  congr 2
  push_cast
  ring

end TetrominoDeposition.Cell.Extra
