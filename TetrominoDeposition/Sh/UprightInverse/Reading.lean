/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/Reading.lean for the bar
with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Flat
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

universe u

variable {n : Counts} {b : Marks} {r s t : Time} {w : Set Time} {x y q : ℤ} {cs : List ℤ}

/-- A path from time r is a path from every slightly later time. -/
lemma later_start (h : Route n b r y w cs x q) (hw : w ⊆ Ioi r) :
    ∃ e : Time, r < e ∧ ∀ r' : Time, r ≤ r' → r' < e → Route n b r' y (w ∩ Ioi r') cs x q := by
  induction h with
  | stop no =>
    exact ⟨r + 1, lt_add_of_pos_right r zero_lt_one, fun _ _ _ => .stop fun u hu => no u hu.1⟩
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    obtain ⟨e, he, H⟩ := ih (fun _ h => h.1)
    refine ⟨min e u, lt_min he (hw hu), fun r' hr hr' => ?_⟩
    have hs : Ioo r u ∩ Ioi r' = Ioo r' u := by
      ext v
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.trans_lt h.1, h.2⟩, h.1⟩⟩
    have ht := H r' hr (hr'.trans_le (min_le_left _ _))
    rw [hs] at ht
    exact .step ⟨hu, hr'.trans_le (min_le_right _ _)⟩ fire hit (fun v hv => last v hv.1) read ht

/-- Countably many starting times up to s, with s itself. -/
def times (s : Time) : Option ℕ → Time
  | none => s
  | some i => min (denseSeq Time i) s

lemma times_le (s : Time) (i : Option ℕ) : times s i ≤ s := by
  cases i with
  | none => exact le_rfl
  | some i => exact min_le_right _ _

lemma times_dense {e : Time} (hr : r < e) (hs : r < s) : ∃ i, r ≤ times s i ∧ times s i < e := by
  obtain ⟨m, hm, hm'⟩ := exists_between (lt_min hr hs)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq Time).exists_mem_open (isOpen_Ioo (a := r) (b := min e s))
    ⟨m, hm, hm'⟩
  refine ⟨some i, le_min hi.1.le hs.le, ?_⟩
  exact (min_le_left _ _).trans_lt (hi.2.trans_le (min_le_left _ _))

/-- Some path to an output in J at time s beats the line of speed v with the penalty. -/
def Over (n : Counts) (s : Time) (J : Set ℤ) (v l a : ℝ) : Prop :=
  ∃ r : Time, r ≤ s ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ), best (3/4) n full r s x y = ↑q ∧
    a < q - ((s : ℝ) - r) * v + l / 2 * |(x : ℝ) - y|

lemma inverse_over (n : Counts) (s : Time) (J : Set ℤ) (v B z : ℝ) :
    inverseExcess n s J v B z ↔ Over n s J v (1 / B) (z * B) := by
  have e (d : ℝ) : d / (2 * B) = 1 / B / 2 * d := by
    rw [div_div, one_div, mul_comm 2 B, div_eq_inv_mul]
  simp only [inverseExcess, Over, e]

/-- The same event read from the field of all windows. -/
def overField (s : Time) (J : Set ℤ) (v l a : ℝ) : Set AnchorField :=
  {X | ∃ (i : Option ℕ) (y : ℤ), y ∈ J ∧ ∃ x : ℤ,
    0 ≤ (X y ⟨(times s i, s), times_le s i⟩).1 (x - y) ∧
    a < (X y ⟨(times s i, s), times_le s i⟩).1 (x - y) - ((s : ℝ) - times s i) * v +
      l / 2 * |(x : ℝ) - y|}

lemma overField_meas (s : Time) (J : Set ℤ) (v l a : ℝ) : MeasurableSet (overField s J v l a) := by
  have hm (y : ℤ) (w : Window) (k : ℤ) : Measurable fun X : AnchorField => (X y w).1 k := by
    fun_prop
  simp only [overField, ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun y => ?_
  rw [ofPred_and]
  refine (MeasurableSet.const (y ∈ J)).inter ?_
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun x => ?_
  rw [ofPred_and]
  exact (measurableSet_le measurable_const (hm _ _ _)).inter
    (measurableSet_lt measurable_const (((hm _ _ _).sub_const _).add_const _))

lemma value_nonneg {v : ℝ} (h : v ∈ valuesAt (3/4) n full r s x y) : 0 ≤ v := by
  obtain ⟨cs, -, rfl⟩ := h
  exact pay_nonneg _

/-- Values of pairs, with −1 for no path. -/
lemma pair_iff (hn : good n) (w : Window) {v : ℝ} :
    best (3/4) n full w.val.1 w.val.2 x y = ↑v ↔ 0 ≤ v ∧ pairValue (3/4) n w x y = v := by
  constructor
  · intro h
    refine ⟨value_nonneg ((best_coe hn w.property).mp h).1, ?_⟩
    rw [pairValue, h, WithBot.unbotD_coe]
  · rintro ⟨h0, h⟩
    by_cases hb : best (3/4) n full w.val.1 w.val.2 x y = ⊥
    · rw [pairValue, hb, WithBot.unbotD_bot] at h
      linarith
    · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
      rw [pairValue, ← ha, WithBot.unbotD_coe] at h
      rw [← ha, h]

lemma over_iff (hn : good n) {v : ℝ} (hv : 0 ≤ v) (s : Time) (J : Set ℤ) (l a : ℝ) :
    Over n s J v l a ↔ anchorField (3/4) n ∈ overField s J v l a := by
  have e (w : Window) (x y : ℤ) : (anchorField (3/4) n y w).1 (x - y) = pairValue (3/4) n w x y := by
    change pairValue (3/4) n w (y + (x - y)) y = _
    rw [add_sub_cancel]
  constructor
  · rintro ⟨r, hr, y, hy, x, q, hq, h⟩
    suffices ∃ i : Option ℕ, r ≤ times s i ∧ ∃ q' : ℝ, q ≤ q' ∧
        best (3/4) n full (times s i) s x y = ↑q' by
      obtain ⟨i, hi, q', hq', hb⟩ := this
      obtain ⟨h0, hp⟩ := (pair_iff hn ⟨(times s i, s), times_le s i⟩).mp hb
      refine ⟨i, y, hy, x, ?_, ?_⟩
      · rw [e, hp]; exact h0
      · rw [e, hp]
        have hc : (r : ℝ) ≤ times s i := NNReal.coe_le_coe.mpr hi
        have := mul_le_mul_of_nonneg_right hc hv
        linarith
    rcases hr.eq_or_lt with rfl | hlt
    · exact ⟨none, le_rfl, q, le_rfl, hq⟩
    obtain ⟨cs, ⟨q₀, hcs⟩, hval⟩ := ((best_coe hn hr).mp hq).1
    obtain ⟨e', he, H⟩ := later_start hcs (fun _ h => h.1)
    obtain ⟨i, hi, hi'⟩ := times_dense he hlt
    have hset : Ioc r s ∩ Ioi (times s i) = Ioc (times s i) s := by
      ext u
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hi.trans_lt h.1, h.2⟩, h.1⟩⟩
    have hc := H _ hi hi'
    rw [hset] at hc
    have hle := le_best (ρ := (3/4)) (b := full) hn (times_le s i) ⟨cs, ⟨q₀, hc⟩, hval⟩
    obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle)
    rw [← hq', WithBot.coe_le_coe] at hle
    exact ⟨i, hi, q', hle, hq'.symm⟩
  · rintro ⟨i, y, hy, x, h0, h⟩
    rw [e] at h0 h
    exact ⟨_, times_le s i, y, hy, x, _,
      (pair_iff hn ⟨(times s i, s), times_le s i⟩).mpr ⟨h0, rfl⟩, h⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma field_ae (hL : AnchorLaws.{u}) (h : Clocks P N) :
    AEMeasurable (fun ω => anchorField (3/4) (N ω)) P :=
  ((hL (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h).1 0).aemeasurable_snd

lemma over_null (hL : AnchorLaws.{u}) (h : Clocks P N) {v : ℝ} (hv : 0 ≤ v) (s : Time)
    (J : Set ℤ) (l a : ℝ) : NullMeasurableSet {ω | Over (N ω) s J v l a} P := by
  refine ((field_ae hL h).nullMeasurableSet_preimage (overField_meas s J v l a)).congr ?_
  filter_upwards [good_ae h] with ω hn
  exact (over_iff hn hv s J l a).symm

/-- A shorter duration is a suffix of the longer one, in law. -/
lemma over_suffix (hL : AnchorLaws.{u}) (h : Clocks P N) {v : ℝ} (hv : 0 ≤ v) (hst : s ≤ t)
    (J : Set ℤ) (H l z : ℝ) :
    P.real {ω | Over (N ω) s J v l (z * H)} ≤ P.real {ω | Upright.Scale.Excess (N ω) t J v H l z} := by
  have hd := ((hL (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h).2.1 (t - s)).measure_mem_eq
    (overField_meas s J v l (z * H))
  have e₁ : P.real {ω | Over (N ω) s J v l (z * H)} =
      P.real {ω | anchorField (3/4) (N ω) ∈ overField s J v l (z * H)} := by
    apply measureReal_congr
    filter_upwards [good_ae h] with ω hn
    exact over_iff hn hv s J l _
  rw [e₁, measureReal_def]
  change (P ((fun ω => anchorField (3/4) (N ω)) ⁻¹' _)).toReal ≤ _
  rw [← hd]
  apply real_event_le
  filter_upwards [good_ae h] with ω hn hω
  obtain ⟨i, y, hy, x, h0, h₁⟩ := hω
  have hts : t - s + s = t := tsub_add_cancel_of_le hst
  have hr := times_le s i
  have hp : t - (s - times s i) = t - s + times s i := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (tsub_le_self.trans hst), NNReal.coe_add, NNReal.coe_sub hst,
      NNReal.coe_sub hr]
    ring
  have e : (anchorField (3/4) (N ω) y (moveWindow (t - s) ⟨(times s i, s), hr⟩)).1 (x - y) =
      pairValue (3/4) (N ω) (moveWindow (t - s) ⟨(times s i, s), hr⟩) x y := by
    change pairValue (3/4) (N ω) _ (y + (x - y)) y = _
    rw [add_sub_cancel]
  rw [e] at h0 h₁
  have hb := (pair_iff hn (moveWindow (t - s) ⟨(times s i, s), hr⟩)).mpr ⟨h0, rfl⟩
  change best (3/4) (N ω) full (t - s + times s i) (t - s + s) x y = _ at hb
  refine ⟨s - times s i, tsub_le_self.trans hst, y, hy, x,
    pairValue (3/4) (N ω) (moveWindow (t - s) ⟨(times s i, s), hr⟩) x y, ?_, ?_⟩
  · rw [hp]
    rw [hts] at hb
    exact hb
  · rw [NNReal.coe_sub hr]
    exact h₁

end TetrominoDeposition.Sh.Upright.Inverse
