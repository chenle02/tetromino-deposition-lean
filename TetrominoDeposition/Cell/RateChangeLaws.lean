/-
Le Chen. Rate change, the laws of the cells: the launches of a clock field in the cells of
schedules are independent Poisson variables; under the density the cells of the field, and
under the product measure the cells of the sum of the field and the extra launches, are
independent Poisson variables with the same rates. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeBins
public import TetrominoDeposition.Cell.DisjointRegions
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}
  {t : ℕ → Time} {O : Finset Observation} {K : ℕ}

/-- The launches in the cells of schedules that may depend on the tag. -/
def bins (τ : Tag → ℕ → Time) (x : ClockField) (q : Tag × ℕ) : ℕ :=
  increments (τ q.1) (x q.1) q.2

lemma bins_meas (τ : Tag → ℕ → Time) : Measurable (bins τ) := by
  refine Measurable.of_eval fun q => ?_
  unfold bins increments
  fun_prop

omit [IsProbabilityMeasure P] in
lemma bins_eval (h : MarkedClocks α P N B) (τ : Tag → ℕ → Time) (q : Tag × ℕ) :
    Measurable (fun ω => bins τ (clocksOf N B ω) q) :=
  (measurable_pi_apply q).comp ((bins_meas τ).comp (clocks_meas h))

lemma bins_law (h : MarkedClocks α P N B) {τ : Tag → ℕ → Time} (hτ : ∀ p, Monotone (τ p))
    (q : Tag × ℕ) :
    HasLaw (fun ω => bins τ (clocksOf N B ω) q)
      (poissonMeasure (intensity α q.1.2 * (τ q.1 (q.2 + 1) - τ q.1 q.2))) P :=
  stream_law h q.1.1 q.1.2 (hτ q.1 q.2.le_succ)

lemma bins_indep (h : MarkedClocks α P N B) {τ : Tag → ℕ → Time} (hτ : ∀ p, Monotone (τ p)) :
    iIndepFun (fun q ω => bins τ (clocksOf N B ω) q) P := by
  let A : Tag × ℕ → Tag → Set Time := fun q p =>
    if p = q.1 then Ioc (τ q.1 q.2) (τ q.1 (q.2 + 1)) else ∅
  have hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p) := by
    rintro p ⟨p1, k⟩ ⟨p2, l⟩ hij
    simp only [A]
    by_cases hi : p = p1
    · by_cases hj : p = p2
      · subst hi
        subst hj
        simp only [↓reduceIte]
        have hne : k ≠ l := fun e => hij (by rw [e])
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact Set.disjoint_left.mpr fun u hu hu' =>
            (hu.2.trans (hτ p (Nat.succ_le_of_lt hlt))).not_gt hu'.1
        · exact Set.disjoint_left.mpr fun u hu hu' =>
            (hu'.2.trans (hτ p (Nat.succ_le_of_lt hlt))).not_gt hu.1
      · simp [hj]
    · simp [hi]
  have hi := (regions_independent h hd).comp
    (fun q (f : Observation → ℕ) => f (q.1, τ q.1 q.2, τ q.1 (q.2 + 1)))
    (fun q => measurable_pi_apply _)
  have e : (fun q ω => bins τ (clocksOf N B ω) q) = fun q =>
      (fun f : Observation → ℕ => f (q.1, τ q.1 q.2, τ q.1 (q.2 + 1))) ∘
        (region (A q) ∘ clocksOf N B) := by
    funext q ω
    simp [bins, increments, region, A, hτ q.1 q.2.le_succ]
  rw [e]
  exact hi

lemma pi_indicator {ι : Type*} (S : Finset ι) (A : ι → Set ℕ) (c : ι → ℕ) :
    (Set.pi (S : Set ι) A).indicator (1 : (ι → ℕ) → ℝ≥0∞) c =
      ∏ q ∈ S, (A q).indicator (1 : ℕ → ℝ≥0∞) (c q) := by
  by_cases hc : c ∈ Set.pi (S : Set ι) A
  · rw [Set.indicator_of_mem hc]
    exact (Finset.prod_eq_one fun q hq => Set.indicator_of_mem (hc q hq) _).symm
  · rw [Set.indicator_of_notMem hc]
    simp only [Set.mem_pi, not_forall] at hc
    obtain ⟨q, hq, hn⟩ := hc
    exact (Finset.prod_eq_zero hq (Set.indicator_of_notMem hn _)).symm

/-- The rate of a cell after the change. -/
def rate (α : unitInterval) (lam : Time) (t : ℕ → Time) (O : Finset Observation)
    (q : Tag × ℕ) : Time :=
  intensity α q.1.2 * (t (q.2 + 1) - t q.2) +
    lam * (cover t O q * (intensity α q.1.2 * (t (q.2 + 1) - t q.2)))

/-- Under the density the cells of the field are independent Poisson
variables at the new rates. -/
lemma tilted_cells (h : MarkedClocks α P N B) (lam : Time) (hO : Proper O) (ht : Monotone t)
    (hg : OnGrid t O K) (S : Finset (Tag × ℕ)) (A : Tag × ℕ → Set ℕ) :
    ∫⁻ ω, density α lam O (clocksOf N B ω) *
        (Set.pi (S : Set (Tag × ℕ)) A).indicator 1 (cells t (clocksOf N B ω)) ∂P =
      ∏ q ∈ S, poissonMeasure (rate α lam t O q) (A q) := by
  classical
  let A' : Tag × ℕ → Set ℕ := fun q => if q ∈ S then A q else univ
  let r : Tag × ℕ → Time := fun q => intensity α q.1.2 * (t (q.2 + 1) - t q.2)
  let g : Tag × ℕ → ℕ → ℝ≥0∞ := fun q c =>
    weight lam (r q) (cover t O q) c * (A' q).indicator 1 c
  have hind : iIndepFun (fun q ω => bins (fun _ => t) (clocksOf N B ω) q) P :=
    bins_indep h (fun _ => ht)
  have pad : ∀ c : Tag × ℕ → ℕ, ∏ q ∈ S, (A q).indicator (1 : ℕ → ℝ≥0∞) (c q) =
      ∏ q ∈ S ∪ O.image (·.1) ×ˢ Finset.range K, (A' q).indicator (1 : ℕ → ℝ≥0∞) (c q) := by
    intro c
    rw [← Finset.prod_subset Finset.subset_union_left (fun q _ hq => by simp [A', hq])]
    exact Finset.prod_congr rfl fun q hq => by simp [A', hq]
  have e1 : ∀ᵐ ω ∂P, density α lam O (clocksOf N B ω) *
      (Set.pi (S : Set (Tag × ℕ)) A).indicator 1 (cells t (clocksOf N B ω)) =
        ∏ q ∈ S ∪ O.image (·.1) ×ˢ Finset.range K,
          g q (bins (fun _ => t) (clocksOf N B ω) q) := by
    filter_upwards [field_paths h] with ω hω
    rw [Finset.prod_mul_distrib, pi_indicator, pad,
      density_ext α lam ht hg (fun p => (hω p).2) Finset.subset_union_right]
    rfl
  have e2 : ∀ q, ∫⁻ ω, g q (bins (fun _ => t) (clocksOf N B ω) q) ∂P =
      poissonMeasure (rate α lam t O q) (A' q) := by
    intro q
    rw [(bins_law h (fun _ => ht) q).lintegral_comp (Measurable.of_discrete).aemeasurable]
    refine tilt lam (r q) (cover t O q) ?_ (A' q)
    rcases cover_le hO q with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by simp only [r]; rw [h1, mul_zero])
  rw [lintegral_congr_ae e1, lintegral_prod_eq_prod_lintegral_of_indepFun _
    (fun q ω => g q (bins (fun _ => t) (clocksOf N B ω) q))
    (hind.comp g fun _ => Measurable.of_discrete)
    (fun q => (Measurable.of_discrete (f := g q)).comp (bins_eval h _ q)),
    Finset.prod_congr rfl fun q _ => e2 q,
    ← Finset.prod_subset Finset.subset_union_left (fun q _ hq => by simp [A', hq])]
  exact Finset.prod_congr rfl fun q hq => by simp [A', hq]

omit [IsProbabilityMeasure P] in
/-- Sums of two independent families of independent Poisson variables on two
spaces. -/
lemma sum_cells {ι : Type*} {W : ι → Ω → ℕ} {V : ι → Ω' → ℕ} (hW : iIndepFun W P)
    (hV : iIndepFun V P') (mW : ∀ q, Measurable (W q)) (mV : ∀ q, Measurable (V q))
    {r r' : ι → Time} (lW : ∀ q, HasLaw (W q) (poissonMeasure (r q)) P)
    (lV : ∀ q, HasLaw (V q) (poissonMeasure (r' q)) P') (S : Finset ι) (A : ι → Set ℕ) :
    (P.prod P') ((fun z : Ω × Ω' => fun q => W q z.1 + V q z.2) ⁻¹' Set.pi (S : Set ι) A) =
      ∏ q ∈ S, poissonMeasure (r q + r' q) (A q) := by
  have hm : MeasurableSet
      ((fun z : Ω × Ω' => fun q => W q z.1 + V q z.2) ⁻¹' Set.pi (S : Set ι) A) := by
    have e : (fun z : Ω × Ω' => fun q => W q z.1 + V q z.2) ⁻¹' Set.pi (S : Set ι) A =
        ⋂ q ∈ S, (fun z : Ω × Ω' => W q z.1 + V q z.2) ⁻¹' A q := by
      ext z; simp [Set.mem_pi]
    rw [e]
    exact Finset.measurableSet_biInter S fun q _ =>
      (((mW q).comp measurable_fst).add ((mV q).comp measurable_snd)) .of_discrete
  have e1 : ∀ ω, P' (Prod.mk ω ⁻¹'
      ((fun z : Ω × Ω' => fun q => W q z.1 + V q z.2) ⁻¹' Set.pi (S : Set ι) A)) =
        ∏ q ∈ S, poissonMeasure (r' q) {v | W q ω + v ∈ A q} := by
    intro ω
    have e : Prod.mk ω ⁻¹'
        ((fun z : Ω × Ω' => fun q => W q z.1 + V q z.2) ⁻¹' Set.pi (S : Set ι) A) =
          ⋂ q ∈ S, V q ⁻¹' {v | W q ω + v ∈ A q} := by
      ext z; simp [Set.mem_pi]
    rw [e, hV.meas_biInter (fun q _ => ⟨_, .of_discrete, rfl⟩)]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← (lV q).map_eq, Measure.map_apply (mV q) .of_discrete]
  rw [Measure.prod_apply hm, lintegral_congr e1,
    lintegral_prod_eq_prod_lintegral_of_indepFun S
      (fun q ω => poissonMeasure (r' q) {v | W q ω + v ∈ A q})
      (hW.comp (fun q w => poissonMeasure (r' q) {v | w + v ∈ A q})
        fun _ => Measurable.of_discrete)
      (fun q => (Measurable.of_discrete
        (f := fun w => poissonMeasure (r' q) {v | w + v ∈ A q})).comp (mW q))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [(lW q).lintegral_comp (f := fun w => poissonMeasure (r' q) {v | w + v ∈ A q})
    (Measurable.of_discrete).aemeasurable]
  exact poisson_add (r q) (r' q) (A q)

/-- Under the product measure the cells of the field with the extra launches
are independent Poisson variables at the new rates. -/
lemma added_cells (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    (ht : Monotone t) (hg : OnGrid t O K) (S : Finset (Tag × ℕ)) (A : Tag × ℕ → Set ℕ) :
    (P.prod P') ((fun z : Ω × Ω' =>
        cells t (clocksOf N B z.1 + added lam O (clocksOf N' B' z.2))) ⁻¹'
          Set.pi (S : Set (Tag × ℕ)) A) =
      ∏ q ∈ S, poissonMeasure (rate α lam t O q) (A q) := by
  let τ : Tag → ℕ → Time := fun p k => lam * elapsed O p (t k)
  have hτ : ∀ p, Monotone (τ p) := fun p => monotone_nat_of_le_succ fun k => by
    simp only [τ]
    rw [elapsed_step ht hg]
    exact mul_le_mul_right le_self_add lam
  have hr : ∀ q : Tag × ℕ, intensity α q.1.2 * (t (q.2 + 1) - t q.2) +
      intensity α q.1.2 * (τ q.1 (q.2 + 1) - τ q.1 q.2) = rate α lam t O q := by
    intro q
    simp only [τ, rate]
    rw [elapsed_step ht hg, mul_add, add_tsub_cancel_left]
    ring
  have ae : (fun z : Ω × Ω' => cells t (clocksOf N B z.1 + added lam O (clocksOf N' B' z.2)))
      =ᵐ[P.prod P'] fun z q =>
        bins (fun _ => t) (clocksOf N B z.1) q + bins τ (clocksOf N' B' z.2) q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (field_paths h),
      Measure.quasiMeasurePreserving_snd.ae (field_paths h')] with z h1 h2
    funext q
    exact cells_add _ _ q ((h1 q.1).2 (ht q.2.le_succ)) ((h2 q.1).2 (hτ q.1 q.2.le_succ))
  rw [measure_congr (ae.preimage _)]
  exact (sum_cells (bins_indep h fun _ => ht) (bins_indep h' hτ)
    (bins_eval h _) (bins_eval h' _)
    (bins_law h fun _ => ht) (bins_law h' hτ) S A).trans
      (Finset.prod_congr rfl fun q _ => by rw [hr q])

end TetrominoDeposition.Cell.Extra
