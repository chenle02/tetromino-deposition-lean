/-
Le Chen. Site redraw proof, the count of the counted sites as a weight on fields, and its
change in one redraw: only sites near the box are lost. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawField
public import TetrominoDeposition.Cell.SiteRedrawTarget

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

universe u

variable {x x' : ClockField} {p s t : Time} {y i : ℤ} {h h' : ℝ} {l d j : ℕ} {G : Set ClockField}

/-- The number of counted sites of a field, infinite if there are infinitely many. -/
def siteCount (x : ClockField) (s t : Time) (y : ℤ) (h : ℝ) : ℝ≥0∞ :=
  ((siteSet x s t y h).encard : ℕ∞)

lemma siteCount_meas (s t : Time) (y : ℤ) (h : ℝ) :
    Measurable fun x : ClockField => siteCount x s t y h := by
  have e : (fun x : ClockField => siteCount x s t y h) = fun x =>
      ∑' i : ℤ, {x : ClockField | i ∈ siteSet x s t y h}.indicator (1 : ClockField → ℝ≥0∞) x := by
    funext x
    rw [siteCount, ← ENNReal.tsum_set_one, tsum_subtype (siteSet x s t y h) fun _ => (1:ℝ≥0∞)]
    exact tsum_congr fun i => rfl
  rw [e]
  exact Measurable.tsum fun i => measurable_one.indicator (siteSet_set s t y h i)

/-- The fields with prefix in G at the time p and a counted site within l of i. -/
def siteGate (G : Set ClockField) (p s t : Time) (y i : ℤ) (h : ℝ) (l : ℕ) : Set ClockField :=
  Redraw.prefixAt p ⁻¹' G ∩ {x | ∃ k ∈ siteSet x s t y h, |i - k| ≤ (l:ℤ)}

lemma siteGate_set (hG : MeasurableSet G) (p s t : Time) (y i : ℤ) (h : ℝ) (l : ℕ) :
    MeasurableSet (siteGate G p s t y i h l) := by
  have e : {x : ClockField | ∃ k ∈ siteSet x s t y h, |i - k| ≤ (l:ℤ)} =
      ⋃ k : ℤ, {x | k ∈ siteSet x s t y h} ∩ {_x | |i - k| ≤ (l:ℤ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  refine (restart_meas (fun _ => p) hG).inter ?_
  rw [e]
  exact MeasurableSet.iUnion fun k => (siteSet_set s t y h k).inter (MeasurableSet.const _)

/-- The power j of the count plus d, on the fields of the gate. -/
def siteWeight (G : Set ClockField) (p s t : Time) (y i : ℤ) (h : ℝ) (l d j : ℕ) :
    ClockField → ℝ≥0∞ :=
  (siteGate G p s t y i h l).indicator fun x => (siteCount x s t y h + d)^j

lemma siteWeight_meas (hG : MeasurableSet G) (p s t : Time) (y i : ℤ) (h : ℝ) (l d j : ℕ) :
    Measurable (siteWeight G p s t y i h l d j) :=
  (((siteCount_meas s t y h).add_const _).pow_const j).indicator (siteGate_set hG p s t y i h l)

lemma siteSet_mono (hh : h ≤ h') : siteSet x s t y h ⊆ siteSet x s t y h' := by
  intro i hi
  filter_upwards [hi] with q hq
  obtain ⟨U,Vs,Vt,hU,hVs,hVt,c,w,hc⟩ := hq
  exact ⟨U,Vs,Vt,hU,hVs,hVt,c,w,by linarith⟩

/-- One redraw does not lower the weight. The prefix is the same, and each counted site
of the old field is counted in the new one or is within K of the box S, together with a
site that is counted in the new field. -/
theorem weight_step (S : Finset ℤ) {K : ℕ}
    (hp : Redraw.prefixAt p x' = Redraw.prefixAt p x)
    (hs : ∀ i ∈ siteSet x s t y h, i ∈ siteSet x' s t y h' ∨ ∃ a ∈ S, |i - a| < (K:ℤ) ∧
      ∃ k ∈ siteSet x' s t y h', |k - a| < (K:ℤ))
    (hl : 2*K ≤ l) (hd : S.card * (2*K) ≤ d) :
    siteWeight G p s t y i h 0 0 j x ≤ siteWeight G p s t y i h' l d j x' := by
  by_cases hx : x ∈ siteGate G p s t y i h 0
  · obtain ⟨hG,k,hk,hik⟩ := hx
    obtain rfl : i = k := by
      have := abs_nonpos_iff.1 (by simpa using hik : |i - k| ≤ 0)
      omega
    have hx' : x' ∈ siteGate G p s t y i h' l := by
      refine ⟨by rw [mem_preimage, hp]; exact hG,?_⟩
      rcases hs i hk with g | ⟨a,-,h₁,k,g,h₂⟩
      · exact ⟨i,g,by simp⟩
      · refine ⟨k,g,?_⟩
        rw [abs_lt] at h₁ h₂
        rw [abs_le]
        constructor <;> omega
    have near : siteSet x s t y h ⊆ siteSet x' s t y h' ∪
        ((S.biUnion fun a => Finset.Ioo (a - K) (a + K) : Finset ℤ) : Set ℤ) := by
      intro k hk
      rcases hs k hk with g | ⟨a,ha,h₁,-⟩
      · exact .inl g
      · rw [abs_lt] at h₁
        exact .inr (Finset.mem_coe.2 (Finset.mem_biUnion.2
          ⟨a,ha,Finset.mem_Ioo.2 ⟨by omega,by omega⟩⟩))
    have card : (S.biUnion fun a => Finset.Ioo (a - K) (a + K) : Finset ℤ).card ≤ d := by
      refine (Finset.card_biUnion_le_card_mul _ _ (2*K) fun a _ => ?_).trans hd
      rw [Int.card_Ioo]
      omega
    have le : siteCount x s t y h ≤ siteCount x' s t y h' + d := by
      have g := (encard_le_encard near).trans (encard_union_le _ _)
      rw [encard_coe_eq_coe_finsetCard] at g
      have g' := g.trans (add_le_add le_rfl (Nat.cast_le.2 card))
      have := ENat.toENNReal_le.2 g'
      rwa [ENat.toENNReal_add, ENat.toENNReal_coe] at this
    rw [siteWeight, siteWeight, indicator_of_mem (show x ∈ siteGate G p s t y i h 0 from ⟨hG,i,hk,by simp⟩),
      indicator_of_mem hx', Nat.cast_zero, add_zero]
    gcongr
  · rw [siteWeight, indicator_of_notMem hx]
    exact zero_le

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- For the clocks the weight is the integrand of the charge. -/
lemma weight_ae (hc : MarkedClocks α μ N M) (hst : s ≤ t) :
    ∀ᵐ w ∂μ, (Redraw.gate N M p G ∩
        {w | ∃ k ∈ FixedCount.sites (N w) (marks (M w)) t s y h, |i - k| ≤ (l:ℤ)}).indicator
      (fun w => ((FixedCount.count (N w) (marks (M w)) t s y h : ℝ≥0∞) + d)^j) w =
      siteWeight G p s t y i h l d j (clocksOf N M w) := by
  filter_upwards [search_event hc.1] with w hw
  have e := field_siteSet hw.1 hst (M w) y h
  have fin : (FixedCount.sites (N w) (marks (M w)) t s y h).Finite := by
    refine (starts_finite (b := marks (M w)) (y := y) hw.1 hst).subset fun k hk hb => ?_
    rw [FixedCount.sites, mem_ofPred_eq, IncrementSupply.right, hb] at hk
    simp [IncrementSupply.lift] at hk
  have c : siteCount (clocksOf N M w) s t y h =
      (FixedCount.count (N w) (marks (M w)) t s y h : ℝ≥0∞) := by
    rw [siteCount, clocksOf, e, ← fin.cast_ncard_eq, ENat.toENNReal_coe]
    rfl
  have m : clocksOf N M w ∈ siteGate G p s t y i h l ↔ w ∈ Redraw.gate N M p G ∩
      {w | ∃ k ∈ FixedCount.sites (N w) (marks (M w)) t s y h, |i - k| ≤ (l:ℤ)} := by
    rw [siteGate, mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, clocksOf, e]
    rfl
  by_cases hm : clocksOf N M w ∈ siteGate G p s t y i h l
  · rw [siteWeight, indicator_of_mem hm, indicator_of_mem (m.1 hm), c]
  · rw [siteWeight, indicator_of_notMem hm, indicator_of_notMem fun g => hm (m.2 g)]

lemma charge_weight (hc : MarkedClocks α μ N M) (hst : s ≤ t) :
    FixedCount.charge μ (Redraw.gate N M p G ∩
        {w | ∃ k ∈ FixedCount.sites (N w) (marks (M w)) t s y h, |i - k| ≤ (l:ℤ)})
      (fun w => FixedCount.count (N w) (marks (M w)) t s y h) d j =
      ∫⁻ w, siteWeight G p s t y i h l d j (clocksOf N M w) ∂μ :=
  lintegral_congr_ae (weight_ae hc hst)

end Competition

end TetrominoDeposition.Cell
