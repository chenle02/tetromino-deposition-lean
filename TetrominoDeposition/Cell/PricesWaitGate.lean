/-
Le Chen. The wait count, last part (4): the site of the cut is read from the prefix, so the
redraw applies at the cut. The costs sum over the sites to the probability of the contact.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FieldContact
public import TetrominoDeposition.Cell.ReplayField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {y a i j : ℤ}

/-- The prefixes over the time t-s whose race has the cut i. -/
def cutGate (τ : Time) (y a i : ℤ) : Set ClockField :=
  {x | ∀ᶠ q : ℕ in atTop, ∃ U, listed x (Finset.Ico (-q : ℤ) (q+1)) τ U ∧ cutOf y a U = i}

lemma cutGate_meas (τ : Time) (y a i : ℤ) : MeasurableSet (cutGate τ y a i) := by
  have e : cutGate τ y a i = ⋃ m : ℕ, ⋂ q : ℕ, ⋂ _ : m ≤ q, ⋃ U : List SKey,
      {x | listed x (Finset.Ico (-q : ℤ) (q+1)) τ U} ∩ {_x | cutOf y a U = i} := by
    ext x
    simp only [cutGate, eventually_atTop, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun U => (listed_set _ _ U).inter (MeasurableSet.const _)

lemma cutGate_unique {τ : Time} {x : ClockField} (h : x ∈ cutGate τ y a i)
    (h' : x ∈ cutGate τ y a j) : i = j := by
  obtain ⟨q,⟨U,hU,e⟩,⟨V,hV,e'⟩⟩ := (h.and h').exists
  rw [← e, ← e', hU.unique hV]

lemma cutGate_cut (hn : good n) (hst : s ≤ t) (B : Bits) (hy : 1 ≤ y) :
    Redraw.prefixAt s (fieldOf n B) ∈
      cutGate (t-s) y a (IncrementSupply.cut n (marks B) t s y a) := by
  filter_upwards [field_race hn hst B y hy a] with q ⟨p,hp,_,hc⟩
  obtain ⟨p',U,hp',hU,e⟩ := field_ftop hn.1 B hst (Finset.Ico (-q : ℤ) (q+1))
  refine ⟨U,hU,?_⟩
  rw [← hc, hp.unique hp']
  simp only [cutOf, e]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

omit [IsProbabilityMeasure μ] in
/-- The gates at the sites are disjoint: they share the mass of any event. -/
lemma gate_sum (hc : MarkedClocks α μ N M) (s τ : Time) (y a : ℤ) (E : Set Ω) :
    ∑' i : ℤ, μ (Redraw.gate N M s (cutGate τ y a i) ∩ E) ≤ μ E := by
  have hm : ∀ i, MeasurableSet (Redraw.gate N M s (cutGate τ y a i)) := fun i =>
    ((restart_meas _).comp (clocks_meas hc)) (cutGate_meas τ y a i)
  have e : ∀ i, μ (Redraw.gate N M s (cutGate τ y a i) ∩ E) =
      μ.restrict E (Redraw.gate N M s (cutGate τ y a i)) := fun i =>
    (Measure.restrict_apply (hm i)).symm
  simp only [e]
  rw [← measure_iUnion (f := fun i => Redraw.gate N M s (cutGate τ y a i))
    (fun i j hij => Set.disjoint_left.2 fun ω h h' => hij (cutGate_unique h h')) hm]
  exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ E)

open IncrementSupply in
/-- The cost of a failure at the cut, all sites together. -/
theorem cost_sites (hc : MarkedClocks α μ N M) (hst : s ≤ t) (hy : 1 ≤ y)
    {A D c₀ h : ℝ} {W : ℕ → ℝ≥0∞} {G F : ℤ → ℕ → Set ClockField}
    (H : ∀ i, ∀ G₀ : Set ClockField, MeasurableSet G₀ →
      μ (Redraw.gate N M s G₀ ∩ Redraw.counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∈ Redraw.failed s (G i) (F i)}) ≤
      ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        W l * μ (Redraw.gate N M s G₀ ∩ Redraw.counted N M t s y a i (D * 2^l)) else 0))
    {E : Set Ω} (hE : ∀ᵐ ω ∂μ, ω ∈ E → Contact (N ω) (marks (M ω)) t s y a h ∧
      fieldOf (N ω) (M ω) ∈ Redraw.failed s (G (cut (N ω) (marks (M ω)) t s y a))
        (F (cut (N ω) (marks (M ω)) t s y a))) :
    μ E ≤ ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
      W l * μ {ω | Contact (N ω) (marks (M ω)) t s y a (D * 2^l)} else 0) := by
  let T := fun i : ℤ => Redraw.gate N M s (cutGate (t-s) y a i)
  calc μ E ≤ μ (⋃ i, T i ∩ Redraw.counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∈ Redraw.failed s (G i) (F i)}) := by
        refine measure_mono_ae ?_
        filter_upwards [hE, (depth_and_good hc.1).2] with ω hω hg h
        obtain ⟨hC,hf⟩ := hω h
        exact mem_iUnion.2 ⟨_,⟨cutGate_cut hg hst (M ω) hy,hC,hC.1⟩,hf⟩
    _ ≤ ∑' i, μ (T i ∩ Redraw.counted N M t s y a i h ∩
        {w | fieldOf (N w) (M w) ∈ Redraw.failed s (G i) (F i)}) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal A * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        W l * μ (T i ∩ Redraw.counted N M t s y a i (D * 2^l)) else 0) :=
        tsum_le_tsum fun i => H i _ (cutGate_meas _ _ _ _)
    _ = ENNReal.ofReal A * ∑' l : ℕ, ∑' i, (if c₀ * h ≤ (2:ℝ)^l then
        W l * μ (T i ∩ Redraw.counted N M t s y a i (D * 2^l)) else 0) := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (tsum_le_tsum fun l => ?_)
        split_ifs with hl
        · rw [ENNReal.tsum_mul_left]
          refine mul_le_mul' le_rfl (le_trans (tsum_le_tsum fun i => measure_mono ?_)
            (gate_sum hc s (t-s) y a _))
          exact inter_subset_inter_right _ fun ω hω => hω.1
        · simp

end Competition

end TetrominoDeposition.Cell
