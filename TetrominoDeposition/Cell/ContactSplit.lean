/-
Le Chen. A contact at a fixed time, split by the cut into good fields and failed tests. Book,
Chapter 15. The cuts are disjoint gates on the prefix, so the sums over the cut cost nothing.
-/
module

public import TetrominoDeposition.Cell.ContactCost

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.ContactSplit

open Graphical IncrementSupply Competition Redraw SpatialTest Slab ContactMarks ContactCost

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {s t : Time} {y a : ℤ}

/-- The gate of the cut i. -/
def cutSet (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ) : Set Ω :=
  {ω | prefixAt s (clocksOf N M ω) ∈ cutGate t s y a i}

omit [IsProbabilityMeasure μ] in
lemma cutSet_meas (hm : MarkedClocks α μ N M) (t s : Time) (y a i : ℤ) :
    MeasurableSet (cutSet N M t s y a i) :=
  ((restart_meas (fun _ => s)).comp (clocks_meas hm)) (cutGate_meas t s y a i)

lemma gate_disjoint (t s : Time) (y a : ℤ) :
    Pairwise (Function.onFun Disjoint fun i => cutGate t s y a i) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  obtain ⟨q,h₁,h₂⟩ := (hi.and hj).exists
  exact h₁.symm.trans h₂

omit [IsProbabilityMeasure μ] in
/-- The parts of an event over the cuts sum to at most its probability. -/
lemma cut_sum (hm : MarkedClocks α μ N M) (t s : Time) (y a : ℤ) (E : Set Ω) :
    ∑' i, μ (cutSet N M t s y a i ∩ E) ≤ μ E := by
  have hd : Pairwise (Function.onFun Disjoint fun i => cutSet N M t s y a i) := fun i j hij =>
    (gate_disjoint t s y a hij).preimage fun ω => prefixAt s (clocksOf N M ω)
  calc ∑' i, μ (cutSet N M t s y a i ∩ E)
      = ∑' i, μ.restrict E (cutSet N M t s y a i) :=
        tsum_congr fun i => (Measure.restrict_apply (cutSet_meas hm t s y a i)).symm
    _ = μ.restrict E (⋃ i, cutSet N M t s y a i) :=
        (measure_iUnion hd fun i => cutSet_meas hm t s y a i).symm
    _ ≤ μ.restrict E univ := measure_mono (subset_univ _)
    _ = μ E := Measure.restrict_apply_univ E

/-- The failed tests at the time s, over all cuts. -/
lemma failed_sum (hm : MarkedClocks α μ N M) (hst : s ≤ t) (hy : 1 ≤ y) (a : ℤ)
    {A D c' om c₀ h : ℝ} (Fl : ℤ → Set ClockField)
    (hR : ∀ i, μ (gate N M s (cutGate t s y a i) ∩ counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∈ Fl i}) ≤
      ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
          μ (gate N M s (cutGate t s y a i) ∩ counted N M t s y a i (D * 2^l)) else 0)) :
    ∑' i, μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
        cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ Fl i} ≤
      ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
          μ {ω | Contact (N ω) (marks (M ω)) t s y a (D * 2^l)} else 0) := by
  have h₁ : ∀ i, μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
        cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ Fl i} ≤
      μ (gate N M s (cutGate t s y a i) ∩ counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∈ Fl i}) := by
    intro i
    refine measure_mono_ae ?_
    filter_upwards [search_event hm.1] with ω hω hE
    obtain ⟨hc,rfl,hF⟩ := hE
    exact ⟨⟨(cutGate_iff hω.1 hst hy (M ω) a _).2 rfl,hc,hc.1⟩,hF⟩
  refine (tsum_le_tsum fun i => (h₁ i).trans (hR i)).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  gcongr with l
  split
  · rw [ENNReal.tsum_mul_left]
    gcongr
    refine le_trans (tsum_le_tsum fun i => measure_mono ?_) (cut_sum hm t s y a _)
    exact fun ω hω => ⟨hω.1,hω.2.1⟩
  · simp

omit [IsProbabilityMeasure μ] in
/-- A contact at the time s: the good fields, by the cost of a redraw, and the
two kinds of failure. -/
theorem time_split (hm : MarkedClocks α μ N M) (s t : Time) (y a : ℤ)
    {h ε R : ℝ} {K m₀ : ℕ} (F₁ F₂ : ℤ → Set ClockField) (hε : 0 < ε)
    (hgood : ∀ i, ENNReal.ofReal ε * μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
        cut (N ω) (marks (M ω)) t s y a = i ∧
        fieldOf (N ω) (M ω) ∉ F₁ i ∧ fieldOf (N ω) (M ω) ∉ F₂ i} ≤
      (K : ℝ≥0∞) * μ {ω | clocksOf N M ω ∈ lateAt t s y a i m₀ R}) :
    μ {ω | Contact (N ω) (marks (M ω)) t s y a h} ≤
      ENNReal.ofReal (K / ε) * ∑ m ∈ Finset.range (m₀+1),
          μ {ω | (clocksOf N M ω,(s:ℝ)) ∈ lastTimes t y a m R} +
        (∑' i, μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
            cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ F₁ i} +
          ∑' i, μ {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
            cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ F₂ i}) := by
  let G : ℤ → Set Ω := fun i => {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
    cut (N ω) (marks (M ω)) t s y a = i ∧
    fieldOf (N ω) (M ω) ∉ F₁ i ∧ fieldOf (N ω) (M ω) ∉ F₂ i}
  have cover : {ω | Contact (N ω) (marks (M ω)) t s y a h} ⊆ ⋃ i, (G i ∪
      ({ω | Contact (N ω) (marks (M ω)) t s y a h ∧
        cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ F₁ i} ∪
      {ω | Contact (N ω) (marks (M ω)) t s y a h ∧
        cut (N ω) (marks (M ω)) t s y a = i ∧ fieldOf (N ω) (M ω) ∈ F₂ i})) := by
    intro ω hω
    refine mem_iUnion.2 ⟨cut (N ω) (marks (M ω)) t s y a,?_⟩
    by_cases h₁ : fieldOf (N ω) (M ω) ∈ F₁ (cut (N ω) (marks (M ω)) t s y a)
    · exact .inr (.inl ⟨hω,rfl,h₁⟩)
    by_cases h₂ : fieldOf (N ω) (M ω) ∈ F₂ (cut (N ω) (marks (M ω)) t s y a)
    · exact .inr (.inr ⟨hω,rfl,h₂⟩)
    · exact .inl ⟨hω,rfl,h₁,h₂⟩
  have good : ∑' i, μ (G i) ≤ ENNReal.ofReal (K / ε) * ∑ m ∈ Finset.range (m₀+1),
      μ {ω | (clocksOf N M ω,(s:ℝ)) ∈ lastTimes t y a m R} := by
    have g₁ : ∀ i, μ (G i) ≤ ENNReal.ofReal (K / ε) *
        μ {ω | clocksOf N M ω ∈ lateAt t s y a i m₀ R} := by
      intro i
      have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
      rw [ENNReal.ofReal_div_of_pos hε, ENNReal.ofReal_natCast, ENNReal.mul_div_right_comm.symm,
        ENNReal.le_div_iff_mul_le (.inl hε') (.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hgood i
    refine (tsum_le_tsum g₁).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    refine (cut_sum hm t s y a (⋃ m ∈ Finset.range (m₀+1),
      {ω | (clocksOf N M ω,(s:ℝ)) ∈ lastTimes t y a m R})).trans' ?_ |>.trans
        (measure_biUnion_finset_le _ _)
    refine tsum_le_tsum fun i => measure_mono fun ω hω => ⟨hω.1,?_⟩
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.1 hω.2
    exact mem_iUnion₂.2 ⟨m,hm,h⟩
  refine (measure_mono cover).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum fun i => (measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _))).trans ?_
  rw [tsum_add, tsum_add]
  gcongr

end TetrominoDeposition.Cell.ContactSplit
