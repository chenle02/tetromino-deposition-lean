module

public import TetrominoDeposition.Cell.DirectionWinners

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {r v u C c t₀ : ℝ} {B : ℝ → ℝ}

/-- Closed integer interval used in the second test. -/
def sites (r : ℝ) := {i : ℤ | |(i:ℝ)| ≤ r}

lemma sites_fin (r : ℝ) : (sites r).Finite := by
  apply (finite_Icc ⌈-r⌉ ⌊r⌋).subset
  intro i hi
  exact ⟨Int.ceil_le.mpr (abs_le.mp hi).1, Int.le_floor.mpr (abs_le.mp hi).2⟩

def peak (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (t : Time) (r : ℝ) (ω : Ω) :=
  sSup ((fun i : ℤ => max (scoreFromZero N (marks ∘ M) .output 0 i t ω - (t:ℝ)*v) 0)
    '' sites r)

omit [MeasurableSpace Ω] in
lemma peak_mem (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (t : Time) (hr : 0 ≤ r) (ω : Ω) :
    ∃ i ∈ sites r, max (scoreFromZero N (marks ∘ M) .output 0 i t ω - (t:ℝ)*v) 0 =
      peak N M v t r ω := by
  have h : (sites r).Nonempty := ⟨0, by simpa [sites]⟩
  exact ((h.image _).isGreatest_csSup ((sites_fin r).image _)).1

lemma peak_ae (hp : MarkedClocks α P N M) (v : ℝ) (t : Time) (r : ℝ) :
    AEMeasurable (peak N M v t r) P := by
  let f := fun (i : ℤ) ω => max (scoreFromZero N (marks ∘ M) .output 0 i t ω - (t:ℝ)*v) 0
  have eq : peak N M v t r = fun ω => ⨆ i : sites r, f i ω := by
    funext ω
    unfold peak iSup
    congr 1
    ext a
    exact ⟨fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩, fun ⟨i,he⟩ => ⟨i,i.property,he⟩⟩
  rw [eq]
  exact AEMeasurable.iSup fun i =>
    ((score_int hp i t 0).aemeasurable.sub_const _).sup_const _

lemma peak_tail (hp : MarkedClocks α P N M) (hpen : IntervalPenalty P N M v B t₀ C c)
    (ht : t₀ ≤ (t:ℝ)) (hb : 0 < B t) (hr : 0 ≤ r) (hr' : r ≤ B t ^ 2) (hu : 1 ≤ u) :
    P.real {ω | u * B t < peak N M v t r ω} ≤ C * Real.exp (-(c*u)) := by
  refine le_trans (real_mono_ae ?_) (hpen t ht 0 u hu)
  filter_upwards [search_event (cell_inputs hp).1] with ω hw
  intro hω
  change u * B t < peak N M v t r ω at hω
  obtain ⟨i,hi,he⟩ := peak_mem N M v t hr ω
  rw [← he, lt_max_iff] at hω
  have hx := hω.resolve_right (not_lt.mpr (mul_nonneg (zero_le_one.trans hu) hb.le))
  obtain ⟨x,q,hq,hf⟩ := flat_winner hw.1 (marks (M ω)) t i
  rw [ht_zero] at hf
  change u * B t < lineScore _ _ _ _ _ _ - _ at hx
  rw [comp_apply, ← hf] at hx
  refine ⟨0,bot_le,x,i,q,by simpa only [sub_zero] using le_trans hi hr',hq,?_⟩
  simp only [NNReal.coe_zero,sub_zero]
  exact hx.trans_le (le_add_of_nonneg_right (by positivity))

end TetrominoDeposition.Cell.Direction
