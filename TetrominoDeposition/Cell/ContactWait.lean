/-
Le Chen. The wait for an E launch beside the cut. Book, Chapter 15. After the wait the prefix
at the site i+1 can be continued to i without loss.
-/
module

public import TetrominoDeposition.Cell.ConnectingRoute
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.Recursion
public import TetrominoDeposition.Cell.StreamSteps
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.ContactWait

open Graphical SpatialTest

/-- No E launch at i+1 in the time (s-h, s]. -/
def silentAt (s h : Time) (i : ℤ) : Set ClockField :=
  {x | x (i+1,true) s - x (i+1,true) (s-h) = 0}

lemma silent_local {s h L : Time} {R : ℝ} (hL : h ≤ L) (hR : 0 ≤ R) (i : ℤ) :
    IsLocal (box s L (i+1) R) (silentAt s h i) := by
  refine ⟨{y | y ((i+1,true),s-h,s) = 0},
    (measurable_pi_apply _) (measurableSet_singleton 0), ?_⟩
  ext x
  have hc : s - h ≤ s ∧ Ioc (s-h) s ⊆ box s L (i+1) R (i+1,true) := by
    refine ⟨tsub_le_self, fun v hv => ⟨by simpa using hR, ?_, hv.2⟩⟩
    exact (tsub_le_tsub_left hL s).trans_lt hv.1
  simp only [silentAt, mem_ofPred_eq, mem_preimage, region]
  rw [ite_eq_left hc]

section Path

variable {n : Counts} {B : Bits} {s h : Time} {i : ℤ}

/-- One E launch at i+1 lets a path from i at the earlier time end at i+1. -/
lemma e_step {u : Time} {a : Time} (hn : good n) (hau : a < u) (hr : ring n (i+1) u)
    (hb : B (i+1, leftLim (n (i+1)) u) = true) : 0 ≤ passage n (marks B) a u i (i+1) := by
  obtain ⟨cs,q,hq,hpos⟩ := self_route (left_answer reads_raise hn (marks B) 0 hau i)
  have hf : fires n (marks B) (i+1) u (cell true) := ⟨hr, by simp [marks, hb]⟩
  obtain ⟨hfoot, hread, hw⟩ := cell_data true
  have hm : (-1:ℤ) ∈ readers (cell true) := by rw [hread]; simp
  have r : Route n (marks B) a (i+1) (Ioc a u) ((-1)::cs) i
      (weight (cell true) ((i+1)-(i+1)) (-1) + q) :=
    .step ⟨hau,le_rfl⟩ hf (by rw [hfoot]; simp) (fun _ hv _ => hv.2) hm
      (by simpa using hq)
  have h0 : weight (cell true) ((i+1)-(i+1)) (-1) = 0 := by
    rw [sub_self, hw _ hm]; simp
  rw [h0, zero_add] at r
  rw [← WithBot.coe_zero]
  exact (WithBot.coe_le_coe.mpr hpos).trans (best_weight hn hau.le ⟨_,r⟩)

/-- After the wait the site i+1 at time s is reached from i without loss. -/
lemma wait_path (hn : good n) (hx : fieldOf n B ∉ silentAt s h i) :
    0 ≤ passage n (marks B) (s-h) s i (i+1) := by
  have hs : regular (stream true n B) := (decomposition n hn.1 B).2 true |>.1
  have hne : stream true n B (i+1) (s-h) ≠ stream true n B (i+1) s := by
    intro he
    exact hx (show stream true n B (i+1) s - stream true n B (i+1) (s-h) = 0 by rw [he]; omega)
  have hex : ∃ u ∈ Ioc (s-h) s, cover (stream true n B) (marks B) (i+1) u := by
    by_contra hno
    push Not at hno
    exact hne ((silent_iff hs tsub_le_self).mp hno)
  obtain ⟨u,hu,hc⟩ := hex
  obtain ⟨hr,hb⟩ := (stream_ring hn.1 B true).mp (cover_iff.mp hc)
  exact passage_join_nonneg hn hu.1.le hu.2 (e_step hn hu.1 hr hb) (passage_stay hn hu.2)

/-- A path on to any later output loses nothing by starting at i before the wait. -/
lemma wait_prefix (hn : good n) (hx : fieldOf n B ∉ silentAt s h i) {t : Time} (hst : s ≤ t)
    (y : ℤ) : passage n (marks B) s t (i+1) y ≤ passage n (marks B) (s-h) t i y :=
  (le_add_of_nonneg_left (wait_path hn hx)).trans (join_bound hn tsub_le_self hst)

lemma stay_prefix (hn : good n) {t : Time} (hst : s ≤ t) (y : ℤ) :
    passage n (marks B) s t i y ≤ passage n (marks B) (s-h) t i y :=
  (le_add_of_nonneg_left (passage_stay hn tsub_le_self)).trans (join_bound hn tsub_le_self hst)

end Path

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

lemma silent_prob (hc : MarkedClocks α μ N M) {s h : Time} (hs : h ≤ s) (i : ℤ) :
    μ {w | fieldOf (N w) (M w) ∈ silentAt s h i} =
      ENNReal.ofReal (Real.exp (-((α:ℝ) * h))) := by
  have hz := (stream_law hc (i+1) true (tsub_le_self : s-h ≤ s)).measureReal_eq
    (p := fun k => k = 0) (measurableSet_singleton (0:ℕ))
  rw [tsub_tsub_cancel_of_le hs] at hz
  change μ.real {w | fieldOf (N w) (M w) ∈ silentAt s h i} =
    (poissonMeasure (intensity α true * h)).real {0} at hz
  have hi : ((intensity α true : Time) : ℝ) = α := by
    simp only [intensity, ite_true]
    rfl
  simp only [poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, NNReal.coe_mul, hi] at hz
  rw [← hz, ofReal_measureReal]

/-- The wait as a list of tests of the redraw. Only entry 0 is active. -/
lemma wait_list (hc : MarkedClocks α μ N M) {h : ℝ} (hh : 1 ≤ h) {s : Time}
    (hs : h.toNNReal ≤ s) (i : ℤ) {om : ℝ} (h0 : 0 < om) :
    ∃ L : ℕ, Redraw.TestList μ N M s i om 1 1 ((α:ℝ)/2) h (fun _ => L) (fun _ => 0) (fun _ => 1)
      (fun k => if k = 0 then univ else ∅) (fun _ => silentAt s h.toNNReal i) := by
  obtain ⟨L,hL,hLh⟩ : ∃ L : ℕ, h ≤ (2:ℝ)^L ∧ (2:ℝ)^L ≤ 2*h := by
    obtain ⟨L,hl,hu⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ) < 2)
    exact ⟨L+1, hu.le, by rw [pow_succ]; linarith⟩
  have hp : (0:ℝ) < 2^L := by positivity
  refine ⟨L, fun k => ⟨by simpa using hL, by
    dsimp only
    split <;> simp, ?_, ?_⟩, fun x j => ?_⟩
  · simp only [tsub_zero, one_mul]
    exact silent_local (Real.toNNReal_le_toNNReal hL) hp.le i
  · rw [silent_prob hc hs, one_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [Real.coe_toNNReal _ (zero_le_one.trans hh)]
    have hpow : (2:ℝ)^((L:ℝ) * (1-om)) ≤ 2^L := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_of_le_one_right (Nat.cast_nonneg L) (by linarith))
    have ha : (0:ℝ) ≤ α := α.property.1
    calc (α:ℝ)/2 * (2:ℝ)^((L:ℝ) * (1-om)) ≤ (α:ℝ)/2 * (2*h) :=
          mul_le_mul_of_nonneg_left (hpow.trans hLh) (by positivity)
      _ = α * h := by ring
  · have hsub : {k : ℕ | L = j ∧ x ∈ (if k = 0 then (univ : Set ClockField) else ∅)} ⊆ {0} := by
      rintro k ⟨-,hk⟩
      by_contra hne
      rw [ite_eq_right (show ¬k = 0 from hne)] at hk
      exact hk
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_singleton]
    have hge : 1 ≤ ⌈(1:ℝ) * (1 + (2:ℝ)^j)^(1:ℝ)⌉₊ := by
      rw [Nat.one_le_ceil_iff]
      positivity
    exact_mod_cast hge

/-- The list fails exactly when the wait does. -/
lemma wait_failed (s h : Time) (i : ℤ) :
    Redraw.failed s (fun k : ℕ => if k = 0 then univ else ∅) (fun _ => silentAt s h i) =
      silentAt s h i := by
  ext x
  simp only [Redraw.failed, mem_ofPred_eq]
  constructor
  · rintro ⟨k,-,hx⟩
    exact hx
  · intro hx
    exact ⟨0, by simp, hx⟩

end Law

end TetrominoDeposition.Cell.ContactWait
