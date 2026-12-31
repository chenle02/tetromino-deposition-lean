/-
Le Chen. Contact probabilities and counts at a fixed launch time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateRecoveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition

universe u

namespace LateBound

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t s : Time}

def contactSet (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a : ℤ) (x : ℝ) : Set Ω :=
  {w | Contact (N w) (marks (M w)) t s y a x}

def hitSet (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (y a i : ℤ) (x : ℝ) : Set Ω :=
  contactSet N M t s y a x ∩
    {w | ((best (N w) (marks (M w)) t y a - x : ℝ) : WithBot ℝ) ≤
      total (N w) (marks (M w)) t s y a i}

omit [MeasurableSpace Ω] in
lemma mono_contact {h x : ℝ} (hx : h ≤ x) (N : Ω → Counts) (M : Ω → Bits)
    (t s : Time) (y a : ℤ) : contactSet N M t s y a h ⊆ contactSet N M t s y a x := by
  intro w hw
  have he := WithBot.coe_le_coe (α := ℝ) |>.mpr
    (sub_le_sub_left hx (best (N w) (marks (M w)) t y a))
  exact ⟨he.trans hw.1, he.trans hw.2⟩

lemma event_null {Φ : Board → ℤ → Profile ℝ → Prop} (hl : Local Φ)
    (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    NullMeasurableSet {w | lineEvent Φ (N w) (M w) t s y a} μ := by
  have hm := (event_meas hl hc hst y hy a).nullMeasurable
    (measurableSet_singleton (1:ℝ≥0∞))
  convert hm using 1
  ext w
  by_cases hw : lineEvent Φ (N w) (M w) t s y a <;> simp [eventInd, hw]

lemma contact_eq (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y a : ℤ) (x : ℝ) :
    {w | lineEvent (fun Z k z => Near Z k z x) (N w) (M w) t s y a} =ᵐ[μ]
      contactSet N M t s y a x := by
  filter_upwards [search_event hc.1] with w hw
  exact near_contact hw.1 hst (marks (M w)) y a x

lemma contact_meas (hc : MarkedClocks α μ N M) (t : Time) (y : ℤ) (hy : 1 ≤ y)
    (a : ℤ) (x : ℝ) :
    AEMeasurable (fun s : ℝ => μ (contactSet N M t s.toNNReal y a x))
      (volume.restrict (Ioc (0:ℝ) (t:ℝ))) := by
  apply (prob_meas (near_local x) hc t y hy a).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact (event_prob (near_local x) hc hst y hy a).trans
    (measure_congr (contact_eq hc hst y a x))

lemma hit_sum (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y)
    (a : ℤ) (x : ℝ) :
    ∑' i, μ (hitSet N M t s y a i x) = countAt μ N M t y a x s := by
  rw [count_sum hc hst y hy a]
  refine tsum_congr fun i => ?_
  rw [event_prob (counted_local i x) hc hst y hy a]
  apply measure_congr
  filter_upwards [search_event hc.1] with w hw
  have hb := joint_best hw.1 hst (marks (M w)) y a
  change (_ ∧ _) ↔ (Near _ _ _ x ∧ _)
  rw [near_contact hw.1 hst, worth_eq hb]
  rfl

omit [IsProbabilityMeasure μ] in
/-- Any random centre charges exactly 2d+1 integers on the event E. -/
lemma window (k : Ω → ℤ) (E : Set Ω) (d : ℕ) (he : NullMeasurableSet E μ)
    (hk : ∀ i : ℤ, NullMeasurableSet {w | |i - k w| ≤ (d:ℤ)} μ) :
    ∑' i : ℤ, μ (E ∩ {w | |i - k w| ≤ (d:ℤ)}) = (2*(d:ℝ≥0∞)+1) * μ E := by
  classical
  let T := fun i : ℤ => E ∩ {w | |i - k w| ≤ (d:ℤ)}
  have hm : ∀ i, AEMeasurable ((T i).indicator (1 : Ω → ℝ≥0∞)) μ :=
    fun i => aemeasurable_const.indicator₀ (he.inter (hk i))
  simp_rw [← lintegral_indicator_one₀ (he.inter (hk _))]
  rw [← lintegral_tsum hm, ← lintegral_indicator_one₀ he,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ E
  · let I := Finset.Icc (k w-d) (k w+d)
    have hi : ∀ i, w ∈ T i ↔ i ∈ I := by
      intro i
      simp only [T, mem_inter_iff, hw, true_and, mem_ofPred_eq, abs_le, I, Finset.mem_Icc]
      omega
    have hs : I.card = 2*d+1 := by unfold I; rw [Int.card_Icc]; omega
    simp only [indicator_apply, hi, hw, ite_true, Pi.one_apply, mul_one]
    rw [tsum_eq_sum (s := I) (fun i h => ite_eq_right h),
      Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun i h => ite_eq_left h),
      Finset.sum_const, nsmul_eq_mul, hs]
    simp
  · simp [T, hw]

end LateBound

end TetrominoDeposition.Cell
