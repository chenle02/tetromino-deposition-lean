/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6e, Chapter 20, with moves of reward 3/4. Adapts
Cell/PowerRate{Parts,Stray}.
-/
module

public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Sh.UprightRate.DisjointBasic
public import TetrominoDeposition.Sh.UprightRate.UpperTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

namespace Upper

open Cell Cell.Competition Cell.Extra Function BarTest
open Anchor (pre span_pre)

open Cell.Rate (shortWin tol)

def TypicalScore : Prop :=
  ∃ n₀ : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ n : ℕ, n₀ ≤ n →
    P {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (n : Time) 0 <
      Growth.speed P N 0 * n - (n : ℝ) ^ ((3 : ℝ) / 5)} ≤ ENNReal.ofReal (1 / 8)

/-- U3. For some τ in (0, 1) the clocks over k³ segments of length k are
rarely not calm, with the depth 73 k⁴ over the horizon, the short windows
of length `shortWin τ k` with depth 73 times that, and the tolerance
`tol τ k`. The threshold does not depend on the clock space. -/
def CalmLikely : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ k₀ : ℕ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ k : ℕ, k₀ ≤ k →
      P {ω | ¬ Calm (N ω) k (k ^ 3) (73 * k ^ 4) (73 * shortWin τ k) (shortWin τ k)
        (Growth.speed P N 0) (tol τ k)} ≤ ENNReal.ofReal (1 / 8)

/-- U2. If on some clock space the gain k^(−1+τ/2)/4 over the time k⁴ has
probability at least exp(−C k³) for all large k, then the rate has the upper
power bound. -/
def UpperOfBoost : Prop :=
  ∀ I : ℝ → ℝ, RateFacts.{u} I → ∀ τ C : ℝ, 0 < τ → τ < 1 → 0 < C →
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (N : Ω → Counts), Clocks P N ∧
        Real.exp (-(C * (k : ℝ) ^ 3)) ≤ gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 4)) →
    RateUpper I

lemma tendsto_natPow_mul_exp (n : ℕ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ n * Real.exp (-(c * (k : ℝ) ^ q))) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := hq.ne'
  have h0 : Tendsto (fun y : ℝ => y ^ ((n : ℝ) / q) * Real.exp (-(c * y))) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / q) c hc
  have h1 : Tendsto (fun x : ℝ => (x ^ q) ^ ((n : ℝ) / q) * Real.exp (-(c * (x ^ q)))) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def] using h0.comp (tendsto_rpow_atTop hq)
  have h2 : Tendsto (fun k : ℕ => ((k : ℝ) ^ q) ^ ((n : ℝ) / q) *
      Real.exp (-(c * ((k : ℝ) ^ q)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using h1.comp tendsto_natCast_atTop_atTop
  refine h2.congr fun k => ?_
  have he : ((k : ℝ) ^ q) ^ ((n : ℝ) / q) = (k : ℝ) ^ n := by
    rw [← Real.rpow_mul (Nat.cast_nonneg k), ← Real.rpow_natCast]
    congr 1
    calc q * ((n : ℝ) / q) = (q * q⁻¹) * (n : ℝ) := by ring
      _ = (n : ℝ) := by rw [mul_inv_cancel₀ hq0, one_mul]
  rw [he]

lemma measure_le_ofReal_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Set Ω} {r : ℝ} (h : P.real S ≤ r) : P S ≤ ENNReal.ofReal r := by
  rw [measureReal_def] at h
  calc P S = ENNReal.ofReal (P S).toReal := (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h

lemma measure_biUnion_card_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α : Type*} (s : Finset α) (E : α → Set Ω) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ s, P (E a) ≤ ENNReal.ofReal r) :
    P (⋃ a ∈ s, E a) ≤ ENNReal.ofReal ((s.card : ℝ) * r) := by
  refine (measure_biUnion_finset_le s E).trans ?_
  calc ∑ a ∈ s, P (E a) ≤ ∑ _a ∈ s, ENNReal.ofReal r := Finset.sum_le_sum h
    _ = ENNReal.ofReal (∑ _a ∈ s, r) := (ENNReal.ofReal_sum_of_nonneg fun i _ => hr).symm
    _ = ENNReal.ofReal ((s.card : ℝ) * r) := by rw [Finset.sum_const, nsmul_eq_mul]

lemma measure_biUnion2_card_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α β : Type*} (s : Finset α) (t : Finset β) (E : α → β → Set Ω) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ s, ∀ b ∈ t, P (E a b) ≤ ENNReal.ofReal r) :
    P (⋃ a ∈ s, ⋃ b ∈ t, E a b) ≤ ENNReal.ofReal (((s.card : ℝ) * t.card) * r) := by
  refine (measure_biUnion_card_le P s (fun a => ⋃ b ∈ t, E a b)
    (mul_nonneg (Nat.cast_nonneg _) hr) fun a ha =>
      measure_biUnion_card_le P t (E a) hr (h a ha)).trans ?_
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

lemma measure_biUnion3_card_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (E : α → β → γ → Set Ω) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, P (E a b c) ≤ ENNReal.ofReal r) :
    P (⋃ a ∈ s, ⋃ b ∈ t, ⋃ c ∈ u, E a b c) ≤
      ENNReal.ofReal ((((s.card : ℝ) * t.card) * u.card) * r) := by
  have hinner : ∀ a ∈ s, P (⋃ b ∈ t, ⋃ c ∈ u, E a b c) ≤
      ENNReal.ofReal (((t.card : ℝ) * u.card) * r) := by
    intro a ha
    exact measure_biUnion2_card_le P t u (E a) hr (h a ha)
  refine (measure_biUnion_card_le P s _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr) hinner).trans ?_
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

lemma tol_exp_bound {D₂ c τ : ℝ} (_hD₂ : 0 < D₂) (hc : 0 < c) {k r : ℕ}
    (hk : 1 ≤ k) (hr : ⌈(k : ℝ) ^ (1 - τ) / 2000⌉₊ ≤ r)
    (hexp : 1 - τ - τ * D₂ = 1 / 2) :
    (c / (2000 * (4 : ℝ) ^ D₂)) * (k : ℝ) ^ (1 / 2 : ℝ) ≤
      c * ((k : ℝ) ^ (-τ) / 4) ^ D₂ * (r : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < (4 : ℝ) ^ D₂ := Real.rpow_pos_of_pos (by norm_num) D₂
  have hδpow : ((k : ℝ) ^ (-τ) / 4) ^ D₂ = (k : ℝ) ^ (-τ * D₂) / (4 : ℝ) ^ D₂ := by
    rw [Real.div_rpow (Real.rpow_nonneg hk0.le (-τ)) (by norm_num) D₂, ← Real.rpow_mul hk0.le]
  have hrR : (k : ℝ) ^ (1 - τ) / 2000 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  calc (c / (2000 * (4 : ℝ) ^ D₂)) * (k : ℝ) ^ (1 / 2 : ℝ)
      = (c / (2000 * (4 : ℝ) ^ D₂)) * ((k : ℝ) ^ (-τ * D₂) * (k : ℝ) ^ (1 - τ)) := by
        rw [← Real.rpow_add hk0]
        congr 2
        linarith only [hexp]
    _ = (c / (4 : ℝ) ^ D₂) * ((k : ℝ) ^ (-τ * D₂)) * ((k : ℝ) ^ (1 - τ) / 2000) := by ring
    _ ≤ (c / (4 : ℝ) ^ D₂) * ((k : ℝ) ^ (-τ * D₂)) * (r : ℝ) := by
        apply mul_le_mul_of_nonneg_left hrR
        positivity
    _ = c * ((k : ℝ) ^ (-τ) / 4) ^ D₂ * (r : ℝ) := by rw [hδpow]; ring

/-- U3: the calm clocks are likely for some `τ` in `(0, 1)` and all large `k`. -/
theorem calmLikely (hS : BarSegment.{u}) :
    CalmLikely.{u} := by
  obtain ⟨D₂, hD₂, ⟨C, c, hC, hc, hplain⟩, -⟩ := hS
  have h1D : 0 < 1 + D₂ := by linarith
  set τ : ℝ := 1 / (2 * (1 + D₂)) with hτdef
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hτ1 : τ < 1 := by
    rw [hτdef, div_lt_one (by positivity : (0 : ℝ) < 2 * (1 + D₂))]
    linarith
  have hexp : 1 - τ - τ * D₂ = 1 / 2 := by
    rw [hτdef]
    field_simp
    ring
  set A : ℝ := c / (2000 * (4 : ℝ) ^ D₂) with hAdef
  have hA : 0 < A := by rw [hAdef]; positivity
  have hG1 : Tendsto (fun k : ℕ => (585 : ℝ) *
      ((k : ℝ) ^ 4 * Real.exp (-(1 * (k : ℝ) ^ (4 : ℝ))))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (585 : ℝ))).mul
      (tendsto_natPow_mul_exp 4 4 1 (by norm_num) one_pos)
  have hG2 : Tendsto (fun k : ℕ => (1170 : ℝ) *
      ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ))))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1170 : ℝ))).mul
      (tendsto_natPow_mul_exp 8 (1 - τ) (1 / 2000) (by linarith) (by norm_num))
  have hG3 : Tendsto (fun k : ℕ => (1170 * C : ℝ) *
      ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ))))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1170 * C)).mul
      (tendsto_natPow_mul_exp 8 (1 / 2) A (by norm_num) hA)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hG1 (1 / 24) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hG2 (1 / 24) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hG3 (1 / 24) (by norm_num)
  refine ⟨τ, hτ0, hτ1, max 1 (max N₁ (max N₂ N₃)), fun Ω _ P _ N hMC k hk => ?_⟩
  simp only [max_le_iff] at hk
  have hk1 : 1 ≤ k := hk.1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
  have hk0R : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1R
  have hg1 : (585 : ℝ) * ((k : ℝ) ^ 4 * Real.exp (-(1 * (k : ℝ) ^ (4 : ℝ)))) < 1 / 24 := by
    have h := hN₁ k hk.2.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hg2 : (1170 : ℝ) * ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ)))) <
      1 / 24 := by
    have h := hN₂ k hk.2.2.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hg3 : (1170 * C : ℝ) * ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))) < 1 / 24 := by
    have h := hN₃ k hk.2.2.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  set K : ℕ := 73 * k ^ 4 with hKdef
  set r₀ : ℕ := shortWin τ k with hr₀def
  set D : ℕ := 73 * r₀ with hDdef
  set Ssite : Finset ℤ := Finset.Icc (-(4 * (K : ℤ))) (4 * (K : ℤ)) with hSsite
  set Sa : Finset ℕ := Finset.range (k ^ 3 * k + 1) with hSa
  set Sj : Finset ℕ := Finset.range (k ^ 3) with hSj
  set Sr : Finset ℕ := Finset.Icc r₀ k with hSr
  have hSsite_card : Ssite.card = 8 * K + 1 := by
    rw [hSsite, Int.card_Icc]
    omega
  have hc_site : ((Ssite.card : ℕ) : ℝ) ≤ 585 * (k : ℝ) ^ 4 := by
    have he : ((Ssite.card : ℕ) : ℝ) = 584 * (k : ℝ) ^ 4 + 1 := by
      rw [hSsite_card, hKdef]
      push_cast
      ring
    linarith only [he, hk4]
  have hc_a : ((Sa.card : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    have he : ((Sa.card : ℕ) : ℝ) = (k : ℝ) ^ 4 + 1 := by
      rw [hSa, Finset.card_range]
      push_cast
      ring
    linarith only [he, hk4]
  have hc_short : (((Sa.card : ℕ) : ℝ) * ((Ssite.card : ℕ) : ℝ)) ≤ 1170 * (k : ℝ) ^ 8 := by
    calc (((Sa.card : ℕ) : ℝ) * ((Ssite.card : ℕ) : ℝ))
        ≤ (2 * (k : ℝ) ^ 4) * (585 * (k : ℝ) ^ 4) :=
          mul_le_mul hc_a hc_site (by positivity) (by positivity)
      _ = 1170 * (k : ℝ) ^ 8 := by ring
  have hc_str : ((((Sj.card : ℕ) : ℝ) * ((Sr.card : ℕ) : ℝ)) * ((Ssite.card : ℕ) : ℝ)) ≤
      1170 * (k : ℝ) ^ 8 := by
    have hj : ((Sj.card : ℕ) : ℝ) = (k : ℝ) ^ 3 := by
      rw [hSj, Finset.card_range]
      push_cast
      ring
    have hr_le : ((Sr.card : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have hcard : Sr.card ≤ k + 1 := by
        rw [hSr, Nat.card_Icc]
        omega
      have hR : ((Sr.card : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at hR
      linarith only [hR, hk1R]
    calc ((((Sj.card : ℕ) : ℝ) * ((Sr.card : ℕ) : ℝ)) * ((Ssite.card : ℕ) : ℝ))
        ≤ ((k : ℝ) ^ 3 * (2 * (k : ℝ))) * (585 * (k : ℝ) ^ 4) := by
          apply mul_le_mul _ hc_site (by positivity) (by positivity)
          exact mul_le_mul (le_of_eq hj) hr_le (by positivity) (by positivity)
      _ = 1170 * (k : ℝ) ^ 8 := by ring
  have hr₀1 : 1 ≤ r₀ := by
    rw [hr₀def, shortWin]
    exact Nat.ceil_pos.mpr (by positivity)
  have hr₀ceil : (k : ℝ) ^ (1 - τ) / 2000 ≤ (r₀ : ℝ) := by
    rw [hr₀def, shortWin]
    exact Nat.le_ceil _
  set Edeep : ℤ → Set Ω := fun x =>
    {ω | chain (N ω) 0 K x (Ioc 0 (Extra.horizon k (k ^ 3)))} with hEdeep
  set Eshort : ℕ → ℤ → Set Ω := fun a x =>
    {ω | chain (N ω) (a : Time) D x (Ioc (a : Time) ((a + r₀ : ℕ) : Time))} with hEshort
  set Estr : ℕ → ℕ → ℤ → Set Ω := fun j r i =>
    {ω | segmentFailure (N ω) (Growth.speed P N 0)
      (((j + 1) * k : ℕ) : Time) (r : Time) i (tol τ k)} with hEstr
  have hsub : {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀
        (Growth.speed P N 0) (tol τ k)} ⊆
      (⋃ x ∈ Ssite, Edeep x) ∪ ((⋃ a ∈ Sa, ⋃ x ∈ Ssite, Eshort a x) ∪
        (⋃ j ∈ Sj, ⋃ r ∈ Sr, ⋃ i ∈ Ssite, Estr j r i)) := by
    intro ω hω
    by_contra hnot
    apply hω
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hch
      apply hnot
      have hx' : x ∈ Ssite := by
        rw [hSsite, Finset.mem_Icc]
        exact abs_le.mp hx
      exact Or.inl (Set.mem_iUnion_of_mem x (Set.mem_iUnion_of_mem hx' hch))
    · intro a ha x hx hch
      apply hnot
      refine Or.inr (Or.inl ?_)
      have ha' : a ∈ Sa := by rw [hSa, Finset.mem_range]; omega
      have hx' : x ∈ Ssite := by
        rw [hSsite, Finset.mem_Icc]
        exact abs_le.mp hx
      exact Set.mem_iUnion_of_mem a (Set.mem_iUnion_of_mem ha'
        (Set.mem_iUnion_of_mem x (Set.mem_iUnion_of_mem hx' hch)))
    · intro j hj r hr₁ hr₂ i hi hstr
      apply hnot
      refine Or.inr (Or.inr ?_)
      have hj' : j ∈ Sj := by rw [hSj, Finset.mem_range]; exact hj
      have hr' : r ∈ Sr := by rw [hSr, Finset.mem_Icc]; exact ⟨hr₁, hr₂⟩
      have hi' : i ∈ Ssite := by rw [hSsite, Finset.mem_Icc]; exact abs_le.mp hi
      exact Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem hj'
        (Set.mem_iUnion_of_mem r (Set.mem_iUnion_of_mem hr'
          (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem hi' hstr)))))
  have hdeep_cell : ∀ x ∈ Ssite, P (Edeep x) ≤ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 4))) := by
    intro x hx
    have hst : (0 : Time) ≤ Extra.horizon k (k ^ 3) := zero_le
    have hT : (((Extra.horizon k (k ^ 3) : Time) : ℝ) - ((0 : Time) : ℝ)) ≤ (k : ℝ) ^ 4 := by
      apply le_of_eq
      simp only [Extra.horizon, NNReal.coe_natCast, NNReal.coe_zero, sub_zero]
      push_cast
      ring
    have hT₀ : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
    have hK : 73 * (k : ℝ) ^ 4 ≤ ((K : ℕ) : ℝ) := by
      apply le_of_eq
      rw [hKdef]
      push_cast
      ring
    have hd := SpatialTest.depth_tail (t := Extra.horizon k (k ^ 3)) (T := (k : ℝ) ^ 4)
      (k := K) (AnchorTest.marked hMC) hst x hT hT₀ hK
    exact measure_le_ofReal_real P hd
  have hshort_cell : ∀ a ∈ Sa, ∀ x ∈ Ssite,
      P (Eshort a x) ≤ ENNReal.ofReal (Real.exp (-(r₀ : ℝ))) := by
    intro a ha x hx
    have hst : (a : Time) ≤ ((a + r₀ : ℕ) : Time) := by
      exact_mod_cast Nat.le_add_right a r₀
    have hT : (((((a + r₀ : ℕ) : Time)) : ℝ) - (((a : Time)) : ℝ)) ≤ (r₀ : ℝ) := by
      apply le_of_eq
      push_cast
      ring
    have hr₀pos : (0 : ℝ) < r₀ := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr₀1
    have hDk : 73 * (r₀ : ℝ) ≤ ((D : ℕ) : ℝ) := by
      apply le_of_eq
      rw [hDdef]
      push_cast
      ring
    have hd := SpatialTest.depth_tail (s := (a : Time)) (t := ((a + r₀ : ℕ) : Time))
      (T := (r₀ : ℝ)) (k := D) (AnchorTest.marked hMC) hst x hT hr₀pos hDk
    exact measure_le_ofReal_real P hd
  have hstr_cell : ∀ j ∈ Sj, ∀ r ∈ Sr, ∀ i ∈ Ssite,
      P (Estr j r i) ≤ ENNReal.ofReal (C * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))) := by
    intro j hj r hr i hi
    have hr_Icc : r₀ ≤ r ∧ r ≤ k := by
      rw [hSr] at hr
      exact Finset.mem_Icc.mp hr
    have h1r_nat : 1 ≤ r := le_trans hr₀1 hr_Icc.1
    have h1r : (1 : Time) ≤ (r : Time) := by exact_mod_cast h1r_nat
    have hrt : (r : Time) ≤ (((j + 1) * k : ℕ) : Time) := by
      have hjk : k ≤ (j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos j)
      exact_mod_cast hr_Icc.2.trans hjk
    have hδ0 : 0 < tol τ k := by
      unfold tol
      exact div_pos (Real.rpow_pos_of_pos hk0R (-τ)) (by norm_num)
    have hδ1 : tol τ k ≤ 1 := by
      unfold tol
      have hle : (k : ℝ) ^ (-τ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1R (by linarith)
      linarith
    have hp := hplain (((j + 1) * k : ℕ) : Time) (r : Time) h1r hrt i (tol τ k) hδ0 hδ1 Ω P N hMC
    unfold Estr
    refine le_trans (measure_le_ofReal_real P hp) (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hrpass : shortWin τ k ≤ r := by
      rw [← hr₀def]
      exact hr_Icc.1
    have hex := tol_exp_bound hD₂ hc hk1 hrpass hexp
    have hδpow : (tol τ k) ^ D₂ = ((k : ℝ) ^ (-τ) / 4) ^ D₂ := by unfold tol; rfl
    rw [hδpow]
    have hrR : ((r : Time) : ℝ) = (r : ℝ) := by simp
    rw [hrR]
    exact neg_le_neg hex
  have hPdeep : P (⋃ x ∈ Ssite, Edeep x) ≤
      ENNReal.ofReal (585 * ((k : ℝ) ^ 4 * Real.exp (-(1 * (k : ℝ) ^ (4 : ℝ))))) := by
    refine (measure_biUnion_card_le P Ssite Edeep (Real.exp_pos _).le hdeep_cell).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_right hc_site (Real.exp_pos (-(k : ℝ) ^ 4)).le
    refine hmul.trans_eq ?_
    have hpow4 : (k : ℝ) ^ (4 : ℝ) = (k : ℝ) ^ 4 := by norm_num
    rw [hpow4, one_mul]
    ring
  have hPshort : P (⋃ a ∈ Sa, ⋃ x ∈ Ssite, Eshort a x) ≤
      ENNReal.ofReal (1170 * ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ))))) := by
    refine (measure_biUnion2_card_le P Sa Ssite Eshort (Real.exp_pos _).le hshort_cell).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h_exp : Real.exp (-(r₀ : ℝ)) ≤ Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ))) := by
      apply Real.exp_le_exp.mpr
      have hx : (1 / 2000) * (k : ℝ) ^ (1 - τ) ≤ (r₀ : ℝ) := by
        linarith only [hr₀ceil]
      exact neg_le_neg hx
    calc (((Sa.card : ℕ) : ℝ) * ((Ssite.card : ℕ) : ℝ)) * Real.exp (-(r₀ : ℝ))
        ≤ (1170 * (k : ℝ) ^ 8) * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ))) :=
          mul_le_mul hc_short h_exp (Real.exp_pos _).le (by positivity)
      _ = 1170 * ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ)))) := by ring
  have hPstr : P (⋃ j ∈ Sj, ⋃ r ∈ Sr, ⋃ i ∈ Ssite, Estr j r i) ≤
      ENNReal.ofReal ((1170 * C : ℝ) *
        ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ))))) := by
    refine (measure_biUnion3_card_le P Sj Sr Ssite Estr
      (by positivity : (0 : ℝ) ≤ C * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))) hstr_cell).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc ((((Sj.card : ℕ) : ℝ) * ((Sr.card : ℕ) : ℝ)) * ((Ssite.card : ℕ) : ℝ)) *
          (C * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ))))
        ≤ (1170 * (k : ℝ) ^ 8) * (C * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hc_str (by positivity)
      _ = (1170 * C : ℝ) * ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))) := by ring
  calc P {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) (tol τ k)}
      ≤ P ((⋃ x ∈ Ssite, Edeep x) ∪ ((⋃ a ∈ Sa, ⋃ x ∈ Ssite, Eshort a x) ∪
          (⋃ j ∈ Sj, ⋃ r ∈ Sr, ⋃ i ∈ Ssite, Estr j r i))) := measure_mono hsub
    _ ≤ P (⋃ x ∈ Ssite, Edeep x) + P ((⋃ a ∈ Sa, ⋃ x ∈ Ssite, Eshort a x) ∪
          (⋃ j ∈ Sj, ⋃ r ∈ Sr, ⋃ i ∈ Ssite, Estr j r i)) := measure_union_le _ _
    _ ≤ P (⋃ x ∈ Ssite, Edeep x) + (P (⋃ a ∈ Sa, ⋃ x ∈ Ssite, Eshort a x) +
          P (⋃ j ∈ Sj, ⋃ r ∈ Sr, ⋃ i ∈ Ssite, Estr j r i)) := by
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (585 * ((k : ℝ) ^ 4 * Real.exp (-(1 * (k : ℝ) ^ (4 : ℝ))))) +
          (ENNReal.ofReal (1170 * ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ))))) +
            ENNReal.ofReal ((1170 * C : ℝ) *
              ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))))) := by
        gcongr
    _ = ENNReal.ofReal ((585 * ((k : ℝ) ^ 4 * Real.exp (-(1 * (k : ℝ) ^ (4 : ℝ))))) +
          (1170 * ((k : ℝ) ^ 8 * Real.exp (-((1 / 2000) * (k : ℝ) ^ (1 - τ)))) +
            (1170 * C : ℝ) * ((k : ℝ) ^ 8 * Real.exp (-(A * (k : ℝ) ^ (1 / 2 : ℝ)))))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (1 / 8) := by
        apply ENNReal.ofReal_le_ofReal
        linarith only [hg1, hg2, hg3]

end Upper

end TetrominoDeposition.Sh.Upright.Gain
