/-
Le Chen. The wait count, part 2b: two launches of one row in a time window that may depend on
other rows. The probability is α exp(-Δ) Δ²/2. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget
public import TetrominoDeposition.Cell.SiteRows
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace IncrementPrices

/-- The clock of one site with its own marks. -/
abbrev Row := (Time → ℕ) × (ℕ → Bool)

/-- Exactly two launches in (s - Δ, s], the earlier one sticky. Traced
backwards from s the sticky launch is the second. -/
def pairIn (Δ s : Time) (x : Row) : Prop :=
  x.1 s = x.1 (s-Δ) + 2 ∧ x.2 (x.1 (s-Δ)) = true

/-- α exp(-Δ) Δ²/2. -/
def pairRate (α : unitInterval) (Δ : Time) : ℝ :=
  (α:ℝ) * (Real.exp (-(Δ:ℝ)) * (Δ:ℝ)^2 / 2)

lemma pairRate_pos {α : unitInterval} {Δ : Time} (hα : 0 < (α:ℝ)) (hΔ : 0 < Δ) :
    0 < pairRate α Δ := by
  have : (0:ℝ) < Δ := hΔ
  unfold pairRate; positivity

/-! ### Reading a count at a variable time -/

/-- A dyadic time strictly after s. -/
def after (k : ℕ) (s : Time) : Time := (⌊s * 2^k⌋₊ + 1 : ℕ) / 2^k

lemma lt_after (k : ℕ) (s : Time) : s < after k s := by
  rw [after, lt_div_iff₀ (by positivity)]
  exact_mod_cast Nat.lt_floor_add_one (s * 2^k)

lemma after_le (k : ℕ) (s : Time) : after k s ≤ s + 1/2^k := by
  rw [after, div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  push_cast
  gcongr
  exact Nat.floor_le (by positivity)

lemma after_tendsto (s : Time) : Tendsto (fun k => after k s) atTop (𝓝[>] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => lt_after k s⟩
  have h : Tendsto (fun k : ℕ => s + 1/2^k) atTop (𝓝 (s+0)) := by
    refine tendsto_const_nhds.add ?_
    simpa only [one_div, inv_pow] using
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ≥0)⁻¹) (by
        rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (lt_after k s).le) (fun k => after_le k s)

/-- The count at s read from dyadic times. -/
def readCount (z : Time × (Time → ℕ)) : ℕ := ⨅ k : ℕ, z.2 (after k z.1)

lemma readCount_meas : Measurable readCount := by
  refine Measurable.iInf fun k => ?_
  have h : Measurable fun z : (Time → ℕ) × ℕ => z.1 ((z.2 + 1 : ℕ) / 2^k : Time) :=
    measurable_from_prod_countable_left fun j =>
      measurable_pi_apply (((j + 1 : ℕ) : Time) / 2^k)
  have hf : Measurable fun z : Time × (Time → ℕ) => ⌊z.1 * 2^k⌋₊ :=
    Nat.measurable_floor.comp (measurable_fst.mul_const _)
  exact h.comp (measurable_snd.prodMk hf)

lemma readCount_eq {f : Time → ℕ} (hm : Monotone f) (hc : IsCadlag f) (s : Time) :
    readCount (s,f) = f s := by
  have hr : Tendsto f (𝓝[>] s) (𝓝 (f s)) := hc.1 s
  have he : ∀ᶠ k in atTop, f (after k s) = f s :=
    ((hr.comp (after_tendsto s)).eventually (IsOpen.mem_nhds (isOpen_discrete {f s}) rfl))
  obtain ⟨k,hk⟩ := he.exists
  refine le_antisymm ?_ (le_ciInf fun k => hm (lt_after k s).le)
  exact (ciInf_le (OrderBot.bddBelow _) k).trans hk.le

/-- A jointly measurable form of `pairIn`. -/
def pairRead (Δ : Time) (z : Time × Row) : Prop :=
  readCount (z.1,z.2.1) = readCount (z.1-Δ,z.2.1) + 2 ∧
    z.2.2 (readCount (z.1-Δ,z.2.1)) = true

lemma pairRead_meas (Δ : Time) : MeasurableSet {z | pairRead Δ z} := by
  have h₁ : Measurable fun z : Time × Row => readCount (z.1,z.2.1) :=
    readCount_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  have h₂ : Measurable fun z : Time × Row => readCount (z.1-Δ,z.2.1) :=
    readCount_meas.comp ((measurable_fst.sub_const Δ).prodMk measurable_snd.fst)
  have h : Measurable fun z : (ℕ → Bool) × ℕ => z.1 z.2 :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact (measurableSet_eq_fun h₁ (h₂.add_const 2)).inter
    (measurableSet_eq_fun (h.comp (measurable_snd.snd.prodMk h₂)) measurable_const)

lemma pairRead_iff {x : Row} (hm : Monotone x.1) (hc : IsCadlag x.1) (Δ s : Time) :
    pairRead Δ (s,x) ↔ pairIn Δ s x := by
  simp only [pairRead, pairIn, readCount_eq hm hc]

/-! ### The probability at a fixed time -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- A mark chosen by the clocks is still sticky with probability α. -/
lemma chosen_mark (h : MarkedClocks α P N B) (i : ℤ) {A : Set Counts} (hA : MeasurableSet A)
    {K : Counts → ℕ} (hK : Measurable K) :
    P.real {ω | N ω ∈ A ∧ B ω (i,K (N ω)) = true} = α * P.real {ω | N ω ∈ A} := by
  have hs : ∀ j : ℕ, MeasurableSet (A ∩ K ⁻¹' {j}) := fun j =>
    hA.inter (hK (measurableSet_singleton j))
  have hb : ∀ j : ℕ, P.real {ω | B ω (i,j) = true} = α := by
    intro j
    have hl := h.2.2.2.2 (i,j)
    have := hl.measureReal_eq (p := fun b => b = true) (measurableSet_singleton true)
    rw [this]
    simp
  have hj : ∀ j : ℕ, P.real {ω | (N ω ∈ A ∧ B ω (i,K (N ω)) = true) ∧ K (N ω) = j} =
      α * P.real {ω | N ω ∈ A ∧ K (N ω) = j} := by
    intro j
    have hm : MeasurableSet {b : Bits | b (i,j) = true} :=
      measurableSet_eq_fun (measurable_pi_apply (i,j)) measurable_const
    have hi := congrArg ENNReal.toReal (h.2.2.1.measure_inter_preimage_eq_mul
      (A ∩ K ⁻¹' {j}) {b : Bits | b (i,j) = true} (hs j) hm)
    rw [ENNReal.toReal_mul] at hi
    have e : {ω | (N ω ∈ A ∧ B ω (i,K (N ω)) = true) ∧ K (N ω) = j} =
        N ⁻¹' (A ∩ K ⁻¹' {j}) ∩ B ⁻¹' {b : Bits | b (i,j) = true} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨⟨a,rfl⟩,b⟩
      · rintro ⟨⟨a,rfl⟩,b⟩; exact ⟨⟨a,b⟩,rfl⟩
    rw [e, measureReal_def, hi, mul_comm]
    exact congrArg₂ _ (hb j) rfl
  have hN := h.1.1
  have hKN : ∀ j, MeasurableSet {ω | K (N ω) = j} := fun j =>
    (hK.comp hN) (measurableSet_singleton j)
  have sum : ∀ E : Set Ω, NullMeasurableSet E P →
      HasSum (fun j : ℕ => P.real {ω | ω ∈ E ∧ K (N ω) = j}) (P.real E) := by
    intro E hE
    have hd : Pairwise (Function.onFun (AEDisjoint P) fun j : ℕ => {ω | ω ∈ E ∧ K (N ω) = j}) :=
      fun a b hab => Disjoint.aedisjoint (Set.disjoint_left.mpr
        fun ω (x : ω ∈ E ∧ K (N ω) = a) (y : ω ∈ E ∧ K (N ω) = b) => hab (x.2.symm.trans y.2))
    have hu : E = ⋃ j : ℕ, {ω | ω ∈ E ∧ K (N ω) = j} := by ext ω; simp
    have hh := measure_iUnion₀ hd fun j => hE.inter (hKN j).nullMeasurableSet
    rw [← hu] at hh
    have ht : ∑' j : ℕ, P {ω | ω ∈ E ∧ K (N ω) = j} ≠ ∞ := hh ▸ measure_ne_top P E
    have := ENNReal.hasSum_toReal ht
    rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← hh] at this
  have hE₁ : MeasurableSet {ω | N ω ∈ A} := hN hA
  have hE₂ : MeasurableSet {ω | N ω ∈ A ∧ B ω (i,K (N ω)) = true} := by
    have hg : Measurable fun z : Bits × ℕ => z.1 (i,z.2) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply (i,j)
    exact hE₁.inter ((hg.comp (h.2.1.prodMk (hK.comp hN))) (measurableSet_singleton true))
  have s₁ := (sum _ hE₁.nullMeasurableSet).mul_left (α:ℝ)
  have s₂ := sum _ hE₂.nullMeasurableSet
  exact s₂.unique (by simpa only [mem_ofPred_eq, hj] using s₁)

/-- Two launches of site i in a fixed window, the earlier one sticky. -/
lemma pair_prob (h : MarkedClocks α P N B) (i : ℤ) {Δ s : Time} (hs : Δ ≤ s) :
    P.real {ω | pairIn Δ s (N ω i,siteBits (B ω) i)} = pairRate α Δ := by
  let A : Set Counts := {n | n i s = n i (s-Δ) + 2}
  have hA : MeasurableSet A := measurableSet_eq_fun ((measurable_pi_apply s).comp
    (measurable_pi_apply i)) (((measurable_pi_apply (s-Δ)).comp (measurable_pi_apply i)).add_const 2)
  have hc := chosen_mark h i hA (K := fun n => n i (s-Δ))
    ((measurable_pi_apply (s-Δ)).comp (measurable_pi_apply i))
  have e : {ω | pairIn Δ s (N ω i,siteBits (B ω) i)} =
      {ω | N ω ∈ A ∧ B ω (i,N ω i (s-Δ)) = true} := rfl
  rw [e, hc, pairRate]
  congr 1
  have hl := h.1.2.2.2.2 i (s-Δ) s tsub_le_self
  rw [tsub_tsub_cancel_of_le hs] at hl
  have hp := hl.measureReal_eq (p := fun j => j = 2) (measurableSet_singleton 2)
  have ea : P.real {ω | N ω ∈ A} = P.real {ω | N ω i s - N ω i (s-Δ) = 2} := by
    refine measureReal_congr ?_
    filter_upwards [h.1.2.1] with ω hω
    have := (hω i).2.1 (tsub_le_self : s-Δ ≤ s)
    change N ω i s = N ω i (s-Δ) + 2 ↔ N ω i s - N ω i (s-Δ) = 2
    omega
  rw [ea, hp]
  have : {x : ℕ | x = 2} = {2} := rfl
  rw [this, poissonMeasure_real_singleton]
  simp

/-! ### A time chosen by other rows -/

/-- The window may end at a time read from data independent of the row. -/
theorem pair_at (h : MarkedClocks α P N B) (i : ℤ) (Δ : Time) {E : Type*} [MeasurableSpace E]
    {Z : Ω → E} (hZ : Measurable Z)
    (hi : IndepFun Z (fun ω => (N ω i,siteBits (B ω) i)) P)
    {S : E → Time} (hS : Measurable S) {A : Set E} (hA : MeasurableSet A)
    (hle : ∀ z ∈ A, Δ ≤ S z) :
    P.real {ω | Z ω ∈ A ∧ pairIn Δ (S (Z ω)) (N ω i,siteBits (B ω) i)} =
      pairRate α Δ * P.real {ω | Z ω ∈ A} := by
  let R := fun ω => (N ω i,siteBits (B ω) i)
  have hR : Measurable R := (h.1.1.eval).prodMk ((siteBits_meas.comp h.2.1).eval)
  have hreg : ∀ᵐ ω ∂P, ∀ s, pairRead Δ (s,R ω) ↔ pairIn Δ s (R ω) := by
    filter_upwards [h.1.2.1] with ω hω s
    exact pairRead_iff (x := R ω) (hω i).2.1 (hω i).2.2 Δ s
  let D : Set (E × Row) := {z | z.1 ∈ A ∧ pairRead Δ (S z.1,z.2)}
  have hD : MeasurableSet D := (measurable_fst hA).inter
    (((hS.comp measurable_fst).prodMk measurable_snd) (pairRead_meas Δ))
  have hrow : ∀ z ∈ A, (P.map R) {x | pairRead Δ (S z,x)} = ENNReal.ofReal (pairRate α Δ) := by
    intro z hz
    have hm : MeasurableSet {x : Row | pairRead Δ (S z,x)} :=
      (measurable_const.prodMk measurable_id) (pairRead_meas Δ)
    rw [Measure.map_apply hR hm,
      ← pair_prob h i (hle z hz), ofReal_measureReal]
    refine measure_congr ?_
    filter_upwards [hreg] with ω hω
    exact hω (S z)
  have e₁ : P {ω | Z ω ∈ A ∧ pairIn Δ (S (Z ω)) (R ω)} = P.map (fun ω => (Z ω,R ω)) D := by
    rw [Measure.map_apply (hZ.prodMk hR) hD]
    refine measure_congr ?_
    filter_upwards [hreg] with ω hω
    exact and_congr_right fun _ => (hω _).symm
  have e₂ : P.map (fun ω => (Z ω,R ω)) D = ENNReal.ofReal (pairRate α Δ) * P {ω | Z ω ∈ A} := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable).1 hi,
      Measure.prod_apply hD]
    have : ∀ z, (P.map R) (Prod.mk z ⁻¹' D) =
        A.indicator (fun _ => ENNReal.ofReal (pairRate α Δ)) z := by
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, ← hrow z hz]
        congr 1; ext x; simp [D, hz]
      · rw [indicator_of_notMem hz]
        have : Prod.mk z ⁻¹' D = ∅ := by ext x; simp [D, hz]
        rw [this, measure_empty]
    simp only [this]
    rw [lintegral_indicator_const hA, Measure.map_apply hZ hA]
    rfl
  have h0 : 0 ≤ pairRate α Δ := by
    unfold pairRate; have := α.2.1; positivity
  rw [measureReal_def, e₁, e₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0]
  rfl

/-- The rows of a finite box are independent of any row outside it. -/
lemma box_indep (h : MarkedClocks α P N B) (I : Finset ℤ) {i : ℤ} (hi : i ∉ I) :
    IndepFun (fun ω (j : I) => (N ω j,siteBits (B ω) j)) (fun ω => (N ω i,siteBits (B ω) i)) P := by
  have hm : ∀ j : ℤ, Measurable fun ω => (N ω j,siteBits (B ω) j) := fun j =>
    (h.1.1.eval).prodMk ((siteBits_meas.comp h.2.1).eval)
  exact ((site_inputs h).indepFun_finset I {i} (Finset.disjoint_singleton_right.2 hi) hm).comp
    measurable_id (measurable_pi_apply (⟨i,Finset.mem_singleton_self i⟩ : ({i} : Finset ℤ)))

end IncrementPrices

end TetrominoDeposition.Cell
