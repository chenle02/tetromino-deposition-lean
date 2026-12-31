/-
Le Chen. L:mix-n-g02: the chance that the extra row pays. In a
wait of κ/2 sticky units it has an E launch such that enough of its launches follow it. The
chance is bounded below by a number that depends on κ alone. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PoissonProof
public import TetrominoDeposition.Cell.IncrementPricesRow
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices

namespace NearTie

/-- The E count and the S count of one row. -/
abbrev Pairs := Bool → Time → ℕ

/-- How many launches of the extra row must follow its E launch, when w is the time between that
launch and the change of colour. -/
def level (α : unitInterval) (w : ℝ) : ℝ :=
  if 1/2 ≤ (α : ℝ) then 4 else (1 - (α : ℝ)) * w + 6 / √(α : ℝ)

/-- The time of the launch with the index k. -/
def launchAt (t : Time) (f : Time → ℕ) (k : ℕ) : Time := arrival (fun _ => f) 0 t k

/-- The E launch k falls within Δ before s, and enough launches of the row lie between. -/
def paysAt (α : unitInterval) (Δ t s : Time) (F : Pairs) (k : ℕ) : Prop :=
  (k < readCount (s,F true) ∧ readCount (s-Δ,F true) ≤ k) ∧
    level α ((s:ℝ) - launchAt t (F true) k) ≤ ((readCount (s,F true) : ℝ) - (k + 1)) +
      ((readCount (s,F false) : ℝ) - readCount (launchAt t (F true) k,F false))

def pays (α : unitInterval) (Δ t : Time) (z : Time × Pairs) : Prop :=
  ∃ k, paysAt α Δ t z.1 z.2 k

lemma level_meas (α : unitInterval) : Measurable (level α) := by
  unfold level
  split_ifs
  · exact measurable_const
  · exact (measurable_id.const_mul (1 - (α:ℝ))).add_const _

lemma launchAt_meas (t : Time) (k : ℕ) : Measurable fun f : Time → ℕ => launchAt t f k :=
  (measurable_arrival 0 t k).comp (Measurable.of_eval fun _ => measurable_id)

attribute [irreducible] launchAt

lemma pays_meas (α : unitInterval) (Δ t : Time) : MeasurableSet {z | pays α Δ t z} := by
  simp only [pays, ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  have f (e : Bool) : Measurable fun z : Time × Pairs => z.2 e :=
    (measurable_pi_apply e).comp measurable_snd
  have c (e : Bool) : Measurable fun z : Time × Pairs => readCount (z.1,z.2 e) :=
    readCount_meas.comp (measurable_fst.prodMk (f e))
  have c1 : Measurable fun z : Time × Pairs => readCount (z.1-Δ,z.2 true) :=
    readCount_meas.comp ((measurable_fst.sub_const Δ).prodMk (f true))
  have u : Measurable fun z : Time × Pairs => launchAt t (z.2 true) k :=
    (launchAt_meas t k).comp (f true)
  have c2 : Measurable fun z : Time × Pairs =>
      readCount (launchAt t (z.2 true) k,z.2 false) :=
    readCount_meas.comp (u.prodMk (f false))
  have r {g : Time × Pairs → ℕ} (hg : Measurable g) : Measurable fun z => (g z : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp hg
  have s1 : MeasurableSet {z : Time × Pairs | k < readCount (z.1,z.2 true)} :=
    measurableSet_lt measurable_const (c true)
  have s2 : MeasurableSet {z : Time × Pairs | readCount (z.1-Δ,z.2 true) ≤ k} :=
    measurableSet_le c1 measurable_const
  have m1 : Measurable fun z : Time × Pairs => (z.1 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst
  have m2 : Measurable fun z : Time × Pairs => (launchAt t (z.2 true) k : ℝ) :=
    measurable_coe_nnreal_real.comp u
  have m3 : Measurable fun z : Time × Pairs => level α ((z.1:ℝ) - launchAt t (z.2 true) k) :=
    (level_meas α).comp (m1.sub m2)
  have m4 : Measurable fun z : Time × Pairs =>
      ((readCount (z.1,z.2 true) : ℝ) - (k + 1)) +
        ((readCount (z.1,z.2 false) : ℝ) - readCount (launchAt t (z.2 true) k,z.2 false)) :=
    ((r (c true)).sub_const _).add ((r (c false)).sub (r c2))
  exact (s1.inter s2).inter (measurableSet_le m3 m4)

/-- An event of a second variable whose chance is at least q for each value of the first. -/
lemma product_bound {Ω E R : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace R]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E} {Y : Ω → R} (hZ : Measurable Z)
    (hY : Measurable Y) (hi : IndepFun Z Y P) {A : Set E} (hA : MeasurableSet A)
    {D : Set (E × R)} (hD : MeasurableSet D) {q : ℝ≥0∞}
    (hq : ∀ z ∈ A, q ≤ P {ω | (z,Y ω) ∈ D}) :
    q * P {ω | Z ω ∈ A} ≤ P {ω | Z ω ∈ A ∧ (Z ω,Y ω) ∈ D} := by
  have e : {ω | Z ω ∈ A ∧ (Z ω,Y ω) ∈ D} =
      (fun ω => (Z ω,Y ω)) ⁻¹' (Prod.fst ⁻¹' A ∩ D) := rfl
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [e, ← Measure.map_apply (hZ.prodMk hY) ((measurable_fst hA).inter hD),
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hY.aemeasurable).1 hi,
    Measure.prod_apply ((measurable_fst hA).inter hD)]
  calc q * P {ω | Z ω ∈ A} = ∫⁻ z, A.indicator (fun _ => q) z ∂P.map Z := by
        rw [lintegral_indicator_const hA, Measure.map_apply hZ hA]; rfl
    _ ≤ _ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz]
          refine (hq z hz).trans (le_of_eq ?_)
          have hm : MeasurableSet (Prod.mk z ⁻¹' (Prod.fst ⁻¹' A ∩ D)) :=
            measurable_prodMk_left ((measurable_fst hA).inter hD)
          rw [Measure.map_apply hY hm]
          congr 1
          ext ω
          simp [hz]
        · rw [indicator_of_notMem hz]; exact bot_le

/-- The chance, a function of the wait alone. -/
def payRate (κ : ℝ) : ℝ :=
  min ((poissonMeasure (κ/2).toNNReal).real {n : ℕ | 5 ≤ n})
    ((1/2 * Real.exp (-(1728/κ))) * (Real.exp (-(κ/4)) - Real.exp (-(κ/2))))

lemma payRate_pos {κ : ℝ} (hκ : 0 < κ) : 0 < payRate κ := by
  refine lt_min ?_ (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))))
  refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := {5}) (by simp))
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (by positivity)]
  positivity

section Chance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {κ : ℝ} {Δ s t : Time}

/-- The two counts of the row c. -/
def rowPairs (N : Ω → Counts) (B : Ω → Bits) (c : ℤ) (ω : Ω) : Pairs :=
  fun e => stream e (N ω) (B ω) c

omit [MeasurableSpace Ω] in
/-- On regular counts the event says what its words say. -/
lemma paysAt_iff {ω : Ω} (hn : regular (N ω)) (c : ℤ) (k : ℕ) :
    paysAt α Δ t s (rowPairs N B c ω) k ↔
      let F := rowPairs N B c ω
      let u := launchAt t (F true) k
      (k < F true s ∧ F true (s-Δ) ≤ k) ∧
        level α ((s:ℝ) - u) ≤ ((F true s : ℝ) - (k + 1)) + ((F false s : ℝ) - F false u) := by
  have h (e : Bool) (v : Time) : readCount (v,rowPairs N B c ω e) = rowPairs N B c ω e v :=
    readCount_eq (((decomposition _ hn (B ω)).2 e).1 c).2.1
      (((decomposition _ hn (B ω)).2 e).1 c).2.2.1 v
  simp only [paysAt, h]

lemma step_law (h : MarkedClocks α P N B) (c : ℤ) (e : Bool) {a b : Time} (hab : a ≤ b)
    (S : Set ℕ) : P.real {ω | rowPairs N B c ω e b - rowPairs N B c ω e a ∈ S} =
      (poissonMeasure (intensity α e * (b - a))).real S := by
  exact ((independentStreams.2 α Ω P N B h).2.2.2.1 (c,e) a b hab).measureReal_eq
    (p := fun n => n ∈ S) MeasurableSet.of_discrete

lemma intensity_true (α : unitInterval) : ((intensity α true : ℝ≥0) : ℝ) = α := rfl

lemma intensity_false (α : unitInterval) : ((intensity α false : ℝ≥0) : ℝ) = 1 - α := by
  have : fraction α ≤ 1 := α.2.2
  rw [intensity, ite_eq_right (by simp), NNReal.coe_sub this]
  rfl

lemma some_launch (μ : ℝ≥0) : (poissonMeasure μ).real {n : ℕ | 1 ≤ n} = 1 - Real.exp (-μ) := by
  have e : {n : ℕ | 1 ≤ n} = {0}ᶜ := by ext n; simp [Nat.one_le_iff_ne_zero]
  rw [e, probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
  simp

/-- Five E launches: the fifth, counted back from s, pays when α ≥ 1/2. -/
lemma pays_fast (h : MarkedClocks α P N B) (hκ : 0 < κ) (h2 : 1/2 ≤ (α : ℝ))
    (hΔ : (α : ℝ) * Δ = κ/2) (hs : Δ ≤ s) (c : ℤ) :
    payRate κ ≤ P.real {ω | pays α Δ t (s,rowPairs N B c ω)} := by
  refine (min_le_left _ _).trans ?_
  have e1 : (κ/2).toNNReal = intensity α true * (s - (s-Δ)) := by
    apply NNReal.coe_injective
    rw [tsub_tsub_cancel_of_le hs, NNReal.coe_mul, intensity_true, hΔ,
      Real.coe_toNNReal _ (by positivity)]
  rw [e1, ← step_law h c true tsub_le_self {n | 5 ≤ n}]
  refine real_event_le ?_
  filter_upwards [regular_ae h.1] with ω hn hω
  have hω : 5 ≤ rowPairs N B c ω true s - rowPairs N B c ω true (s-Δ) := hω
  have hF (e : Bool) := ((decomposition _ hn (B ω)).2 e).1 c
  refine ⟨rowPairs N B c ω true s - 5,(paysAt_iff hn c _).mpr ?_⟩
  change (_ - 5 < rowPairs N B c ω true s ∧ rowPairs N B c ω true (s-Δ) ≤ _ - 5) ∧
    level α ((s:ℝ) - _) ≤ _
  refine ⟨⟨by omega,by omega⟩,?_⟩
  have hu : launchAt t (rowPairs N B c ω true) (rowPairs N B c ω true s - 5) ≤ s := by
    unfold launchAt
    exact arrival_le (n := fun _ => rowPairs N B c ω true) (a := 0) (hF true).2.1
      (show rowPairs N B c ω true s - 5 < rowPairs N B c ω true s by omega)
  have h3 : (rowPairs N B c ω false (launchAt t (rowPairs N B c ω true)
      (rowPairs N B c ω true s - 5)) : ℝ) ≤ rowPairs N B c ω false s :=
    Nat.cast_le.mpr ((hF false).2.1 hu)
  rw [level, ite_eq_left h2, Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- The last E launch before s falls in the older half of the wait. -/
def olderHalf (Δ t s : Time) : Set (Time → ℕ) :=
  {f | (f (s-Δ/2) = f s ∧ f (s-Δ) < f (s-Δ/2)) ∧
    s - Δ ≤ launchAt t f (f s - 1) ∧ launchAt t f (f s - 1) ≤ s - Δ/2}

/-- Enough S launches after it. -/
def followed (α : unitInterval) (t s : Time) : Set ((Time → ℕ) × (Time → ℕ)) :=
  {z | level α ((s:ℝ) - launchAt t z.1 (z.1 s - 1)) ≤
    (z.2 s : ℝ) - readCount (launchAt t z.1 (z.1 s - 1),z.2)}

lemma last_meas (t s : Time) : Measurable fun f : Time → ℕ => launchAt t f (f s - 1) := by
  have h1 : Measurable (uncurry (launchAt t)) :=
    measurable_from_prod_countable_left fun j => launchAt_meas t j
  have h2 : Measurable fun f : Time → ℕ => f s - 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp (measurable_pi_apply s)
  have h3 : Measurable fun f : Time → ℕ => (f,f s - 1) := measurable_id.prodMk h2
  exact h1.comp h3

lemma olderHalf_meas (Δ t s : Time) : MeasurableSet (olderHalf Δ t s) := by
  have ev (v : Time) : Measurable fun f : Time → ℕ => f v := measurable_pi_apply v
  exact ((measurableSet_eq_fun (ev _) (ev s)).inter (measurableSet_lt (ev _) (ev _))).inter
    ((measurableSet_le measurable_const (last_meas t s)).inter
      (measurableSet_le (last_meas t s) measurable_const))

lemma followed_meas (α : unitInterval) (t s : Time) : MeasurableSet (followed α t s) := by
  have mu : Measurable fun z : (Time → ℕ) × (Time → ℕ) => launchAt t z.1 (z.1 s - 1) :=
    (last_meas t s).comp measurable_fst
  have r {g : (Time → ℕ) × (Time → ℕ) → ℕ} (hg : Measurable g) :
      Measurable fun z => (g z : ℝ) := (Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp hg
  have m1 : Measurable fun z : (Time → ℕ) × (Time → ℕ) =>
      level α ((s:ℝ) - launchAt t z.1 (z.1 s - 1)) :=
    (level_meas α).comp ((measurable_coe_nnreal_real.comp mu).const_sub (s:ℝ))
  have m2 : Measurable fun z : (Time → ℕ) × (Time → ℕ) => z.2 s :=
    (measurable_pi_apply s).comp measurable_snd
  exact measurableSet_le m1 ((r m2).sub (r (readCount_meas.comp (mu.prodMk measurable_snd))))

lemma older_prob (h : MarkedClocks α P N B) (hΔ : (α : ℝ) * Δ = κ/2) (hs : Δ ≤ s)
    (hst : s ≤ t) (c : ℤ) : Real.exp (-(κ/4)) - Real.exp (-(κ/2)) ≤
      P.real {ω | rowPairs N B c ω true ∈ olderHalf Δ t s} := by
  have hh : Δ/2 ≤ Δ := half_le_self bot_le
  have p1 := step_law h c true (tsub_le_self : s - Δ ≤ s) {n | 1 ≤ n}
  have p2 := step_law h c true (tsub_le_self : s - Δ/2 ≤ s) {n | 1 ≤ n}
  rw [some_launch, tsub_tsub_cancel_of_le hs, NNReal.coe_mul, intensity_true, hΔ] at p1
  rw [some_launch, tsub_tsub_cancel_of_le (hh.trans hs), NNReal.coe_mul, intensity_true,
    show ((Δ/2 : Time) : ℝ) = Δ/2 by push_cast; rfl,
    show (α:ℝ)*((Δ:ℝ)/2) = κ/4 by linarith] at p2
  have key : P.real {ω | rowPairs N B c ω true s - rowPairs N B c ω true (s-Δ) ∈ {n | 1 ≤ n}} ≤
      P.real {ω | rowPairs N B c ω true ∈ olderHalf Δ t s} +
        P.real {ω | rowPairs N B c ω true s - rowPairs N B c ω true (s-Δ/2) ∈ {n | 1 ≤ n}} := by
    refine (real_event_le ?_).trans (measureReal_union_le _ _)
    filter_upwards [regular_ae h.1] with ω hn hω
    by_cases h4 : 1 ≤ rowPairs N B c ω true s - rowPairs N B c ω true (s-Δ/2)
    · exact Or.inr h4
    left
    have hω : 1 ≤ rowPairs N B c ω true s - rowPairs N B c ω true (s-Δ) := hω
    have hr := ((decomposition _ hn (B ω)).2 true).1
    have hm := (hr c).2.1
    have m1 : rowPairs N B c ω true (s-Δ/2) ≤ rowPairs N B c ω true s := hm tsub_le_self
    have m2 : rowPairs N B c ω true s ≤ rowPairs N B c ω true t := hm hst
    refine ⟨⟨by omega,by omega⟩,?_,?_⟩
    · unfold launchAt
      exact (before_arrival hr (a := c)
        (show rowPairs N B c ω true s - 1 < rowPairs N B c ω true t by omega)
        (show rowPairs N B c ω true (s-Δ) ≤ rowPairs N B c ω true s - 1 by omega)).le
    · unfold launchAt
      exact arrival_le (n := stream true (N ω) (B ω)) (a := c) hm
        (show rowPairs N B c ω true s - 1 < rowPairs N B c ω true (s-Δ/2) by omega)
  rw [p1, p2] at key
  linarith

lemma followed_prob (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (h2 : ¬ 1/2 ≤ (α : ℝ)) (hΔ : (α : ℝ) * Δ = κ/2) (hs : Δ ≤ s) (c : ℤ) (f : Time → ℕ)
    (hf : f ∈ olderHalf Δ t s) : ENNReal.ofReal (1/2 * Real.exp (-(1728/κ))) ≤
      P {ω | (f,rowPairs N B c ω false) ∈ followed α t s} := by
  obtain ⟨-,a3,a4⟩ := hf
  set u := launchAt t f (f s - 1) with hu
  have hus : u ≤ s := a4.trans tsub_le_self
  have w1 : (Δ:ℝ)/2 ≤ (s:ℝ) - u := by
    have := NNReal.coe_le_coe.mpr a4
    rw [NNReal.coe_sub ((half_le_self bot_le).trans hs)] at this
    push_cast at this
    linarith
  have w2 : (s:ℝ) - u ≤ Δ := by
    have := NNReal.coe_le_coe.mpr a3
    rw [NNReal.coe_sub hs] at this
    linarith
  have em : ((intensity α false * (s - u) : ℝ≥0) : ℝ) = (1-α) * ((s:ℝ) - u) := by
    rw [NNReal.coe_mul, intensity_false, NNReal.coe_sub hus]
  have hα1 : (α:ℝ) ≤ 1/2 := (not_le.mp h2).le
  have eΔ : (Δ:ℝ) = κ/2/α := by rw [← hΔ]; field_simp
  have hp := poissonExcess κ hκ hκ1 α hα hα1 (intensity α false * (s - u))
    (by
      rw [em, show κ/4*((1-(α:ℝ))/α) = (1-α)*(κ/2/α/2) by ring, ← eΔ]
      exact mul_le_mul_of_nonneg_left w1 (by linarith))
    (by
      rw [em, show κ/2*((1-(α:ℝ))/α) = (1-α)*(κ/2/α) by ring, ← eΔ]
      exact mul_le_mul_of_nonneg_left w2 (by linarith))
  rw [← step_law h c false hus] at hp
  refine (ENNReal.ofReal_le_ofReal hp).trans ?_
  rw [ofReal_measureReal]
  refine measure_mono_ae ?_
  filter_upwards [regular_ae h.1] with ω hn hω
  have hF : rowPairs N B c ω false 0 = 0 ∧ Monotone (rowPairs N B c ω false) ∧
      IsCadlag (rowPairs N B c ω false) ∧ _ := ((decomposition _ hn (B ω)).2 false).1 c
  have h6 := hω.1
  rw [em, Nat.cast_sub (hF.2.1 hus)] at h6
  change level α ((s:ℝ) - u) ≤ (rowPairs N B c ω false s : ℝ) -
    readCount (u,rowPairs N B c ω false)
  rw [readCount_eq hF.2.1 hF.2.2.1, level, ite_eq_right h2]
  have hq : 0 < √(α:ℝ) := Real.sqrt_pos.mpr hα
  have h7 := (div_le_iff₀' hq).mpr h6
  change 6/√(α:ℝ) ≤ (rowPairs N B c ω false s : ℝ) - rowPairs N B c ω false u -
    (1-α) * ((s:ℝ) - u) at h7
  linarith

/-- One E launch in the older half, then enough S launches, pay when α < 1/2. -/
lemma pays_slow (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (h2 : ¬ 1/2 ≤ (α : ℝ)) (hΔ : (α : ℝ) * Δ = κ/2) (hs : Δ ≤ s) (hst : s ≤ t) (c : ℤ) :
    payRate κ ≤ P.real {ω | pays α Δ t (s,rowPairs N B c ω)} := by
  refine (min_le_right _ _).trans ?_
  have hall := independentStreams.2 α Ω P N B h
  have key := product_bound (hall.1 (c,true)) (hall.1 (c,false))
    (hall.2.1.indepFun (i := (c,true)) (j := (c,false)) (by simp)) (olderHalf_meas Δ t s)
    (followed_meas α t s) (followed_prob h hα hκ hκ1 h2 hΔ hs c)
  have q0 : 0 ≤ 1/2 * Real.exp (-(1728/κ)) := by positivity
  refine (mul_le_mul_of_nonneg_left (older_prob h hΔ hs hst c) q0).trans ?_
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal q0] at h3
  refine h3.trans (real_event_le ?_)
  filter_upwards [regular_ae h.1] with ω hn hω
  obtain ⟨⟨⟨a1,a2⟩,a3,a4⟩,d⟩ := hω
  have hF : rowPairs N B c ω false 0 = 0 ∧ Monotone (rowPairs N B c ω false) ∧
      IsCadlag (rowPairs N B c ω false) ∧ _ := ((decomposition _ hn (B ω)).2 false).1 c
  generalize hZ : stream true (N ω) (B ω) c = f at a1 a2 a3 a4 d
  have hZ' : rowPairs N B c ω true = f := hZ
  refine ⟨f s - 1,(paysAt_iff hn c _).mpr ?_⟩
  change (_ < rowPairs N B c ω true s ∧ rowPairs N B c ω true (s-Δ) ≤ _) ∧
    level α ((s:ℝ) - launchAt t (rowPairs N B c ω true) _) ≤
      ((rowPairs N B c ω true s : ℝ) - _) + ((rowPairs N B c ω false s : ℝ) -
        rowPairs N B c ω false (launchAt t (rowPairs N B c ω true) _))
  rw [hZ']
  refine ⟨⟨by omega,by omega⟩,?_⟩
  have d' : level α ((s:ℝ) - launchAt t f (f s - 1)) ≤ (rowPairs N B c ω false s : ℝ) -
    readCount (launchAt t f (f s - 1),rowPairs N B c ω false) := d
  rw [readCount_eq hF.2.1 hF.2.2.1] at d'
  refine d'.trans (le_of_eq ?_)
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem pays_prob (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hκ : 0 < κ) (hκ1 : κ < 1/4)
    (hΔ : (α : ℝ) * Δ = κ/2) (hs : Δ ≤ s) (hst : s ≤ t) (c : ℤ) :
    payRate κ ≤ P.real {ω | pays α Δ t (s,rowPairs N B c ω)} := by
  by_cases h2 : 1/2 ≤ (α : ℝ)
  · exact pays_fast h hκ h2 hΔ hs c
  · exact pays_slow h hα hκ hκ1 h2 hΔ hs hst c

end Chance

end NearTie

end TetrominoDeposition.Mix
