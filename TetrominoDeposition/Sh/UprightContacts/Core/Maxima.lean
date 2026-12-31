/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Maxima, Price, Time.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Prefix
public import TetrominoDeposition.Sh.UprightContacts.Core.Switch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources}

/-- M for one list, before adding any price. Only nonempty lists are used. -/
def classBest (n : Counts) (t : Time) (A : Sources) : ℝ :=
  if h : A.toFinset.Nonempty then
    A.toFinset.sup' h fun z => continuation n t z.1 + z.2
  else 0

/-- Every cut gives the same optimum, with attainment. -/
lemma classBest_cut (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hst : s ≤ t) (hA : A ≠ []) :
    IsGreatest (range fun i => arrivalScore n t s A i + (continuation n s i : WithBot ℝ))
      (classBest n t A : WithBot ℝ) := by
  have ha := (List.toFinset_nonempty_iff A).mpr hA
  let f := fun z : ℤ × ℝ => continuation n t z.1 + z.2
  have top : classBest n t A = A.toFinset.sup' ha f := dite_eq_left ha
  have upper (i : ℤ) : arrivalScore n t s A i + (continuation n s i : WithBot ℝ) ≤
      (classBest n t A : WithBot ℝ) := by
    obtain ⟨z, hz, he⟩ := exists_offer_eq_arrivalScore n t s i hA
    rw [he, add_right_comm]
    refine (add_le_add_left ((continuation_cut hp hs hn hst z.1).2 (mem_range_self i)) _).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe, top]
    exact Finset.le_sup' f (List.mem_toFinset.mpr hz)
  refine ⟨?_, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup' ha f
  obtain ⟨i, hi⟩ := (continuation_cut hp hs hn hst z.1).1
  refine ⟨i, le_antisymm (upper i) ?_⟩
  rw [top, he]
  dsimp only [f]
  rw [WithBot.coe_add, ← hi, add_right_comm]
  exact add_le_add_left (offer_le_arrivalScore n t s i (List.mem_toFinset.mp hz)) _

/-- Mᵃ on the whole record. The price is charged only to B. -/
def jointBest (n : Counts) (t : Time) (A B : Sources) (a : ℤ) : ℝ :=
  max (classBest n t A) (classBest n t B + a)

lemma total_eq_max (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) :
    total n t s A B a i =
      max (arrivalScore n t s A i + (continuation n s i : WithBot ℝ))
        (arrivalScore n t s B i + (continuation n s i : WithBot ℝ) + ((a : ℝ) : WithBot ℝ)) := by
  unfold total priced
  dsimp only
  rw [← max_add_add_right, add_right_comm (arrivalScore n t s B i)]
  rfl

lemma jointBest_cut (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) (a : ℤ) :
    IsGreatest (range (total n t s A B a)) (jointBest n t A B a : WithBot ℝ) := by
  have L := classBest_cut hp hs hn hst hA
  have R := classBest_cut hp hs hn hst hB
  have upper (i : ℤ) : total n t s A B a i ≤ (jointBest n t A B a : WithBot ℝ) := by
    rw [total_eq_max]
    refine max_le ((L.2 (mem_range_self i)).trans (WithBot.coe_le_coe.mpr (le_max_left _ _)))
      ((add_le_add_left (R.2 (mem_range_self i)) _).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    exact le_max_right _ _
  refine ⟨?_, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  rcases le_total (classBest n t B + a) (classBest n t A) with h | h
  · obtain ⟨i, hi⟩ := L.1
    refine ⟨i, le_antisymm (upper i) ?_⟩
    rw [total_eq_max, jointBest, max_eq_left h, ← hi]
    exact le_max_left _ _
  · obtain ⟨i, hi⟩ := R.1
    refine ⟨i, le_antisymm (upper i) ?_⟩
    rw [total_eq_max, jointBest, max_eq_right h, WithBot.coe_add, ← hi]
    exact le_max_right _ _

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {a : ℤ} {h d : ℝ}

/-- Two best labelled prefixes of opposite colours can both reach level d.
Unlike a contact, this does not require adjacent sites. -/
def Both (n : Counts) (t s : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Prop :=
  let p := priced n t s A B a
  let V := total n t s A B a
  ∃ i j : ℤ, opposite (p i) (p j) ∧ (d : WithBot ℝ) ≤ V i ∧ (d : WithBot ℝ) ≤ V j

lemma Both.mono {d' : ℝ} (h : Both n t s A B a d) (hle : d' ≤ d) :
    Both n t s A B a d' := by
  obtain ⟨i, j, hcol, hi, hj⟩ := h
  exact ⟨i, j, hcol, (WithBot.coe_le_coe.mpr hle).trans hi,
    (WithBot.coe_le_coe.mpr hle).trans hj⟩

lemma Contact.both (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    Both n t s A B a (jointBest n t A B a - h) := by
  obtain ⟨i, hi, hv⟩ := e
  obtain ⟨k, hk⟩ := (jointBest_cut hp hs hn hst hA hB a).1
  have aux (j : ℤ) (hjk : total n t s A B a k ≤ total n t s A B a j + (h : WithBot ℝ)) :
      ((jointBest n t A B a - h : ℝ) : WithBot ℝ) ≤ total n t s A B a j := by
    rw [hk] at hjk
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  exact ⟨i, i + 1, hi, aux i (hv k).1, aux _ (hv k).2⟩

/-- Each qualifying site bounds d by its own class maximum. This
argument works in either colour order and also at a tie for A. -/
lemma Both.le_classes (e : Both n t s A B a d) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    d ≤ classBest n t A ∧ d ≤ classBest n t B + a := by
  have left (i : ℤ) (hi : (d : WithBot ℝ) ≤ total n t s A B a i)
      (hl : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1) :
      d ≤ classBest n t A := by
    unfold total at hi
    dsimp only at hi
    rw [max_eq_left hl] at hi
    exact WithBot.coe_le_coe.mp (hi.trans ((classBest_cut hp hs hn hst hA).2 (mem_range_self i)))
  have right (j : ℤ) (hj : (d : WithBot ℝ) ≤ total n t s A B a j)
      (hr : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
      d ≤ classBest n t B + a := by
    unfold total at hj
    dsimp only at hj
    rw [max_eq_right hr.le] at hj
    simp only [priced, add_right_comm (arrivalScore n t s B j) ((a : ℝ) : WithBot ℝ)] at hj
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add]
    exact hj.trans (add_le_add_left ((classBest_cut hp hs hn hst hB).2 (mem_range_self j)) _)
  obtain ⟨i, j, hcol, hi, hj⟩ := e
  rcases hcol with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact ⟨left i hi hl, right j hj hr⟩
  · exact ⟨left j hj hl, right i hi hr⟩

lemma Both.price (e : Both n t s A B a (jointBest n t A B a - h))
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hst : s ≤ t)
    (hA : A ≠ []) (hB : B ≠ []) :
    |(a : ℝ) - (classBest n t A - classBest n t B)| ≤ h := by
  obtain ⟨ha, hb⟩ := e.le_classes hp hs hn hst hA hB
  unfold jointBest at ha hb
  rw [abs_le]
  constructor
  · linarith only [hb, le_max_left (classBest n t A) (classBest n t B + a)]
  · linarith only [ha, le_max_right (classBest n t A) (classBest n t B + a)]

lemma Contact.price (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hA : A ≠ []) (hB : B ≠ []) :
    |(a : ℝ) - (classBest n t A - classBest n t B)| ≤ h :=
  (e.both hp hs hn hst hA hB).price hp hs hn hst hA hB

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {h : ℝ}

/-- An interval of length 2h contains at most 2h+1 integer prices.
This includes h = 0 and an interval with no integer in it. -/
lemma price_sum_le (x : ℝ) (hh : 0 ≤ h) (f : ℤ → ℝ≥0∞) (K : ℝ≥0∞)
    (support : ∀ a, f a ≠ 0 → |(a : ℝ) - x| ≤ h) (bound : ∀ a, f a ≤ K) :
    ∑' a, f a ≤ ENNReal.ofReal (2 * h + 1) * K := by
  let W := Finset.Icc ⌈x - h⌉ ⌊x + h⌋
  have hcard : (W.card : ℝ) ≤ 2 * h + 1 := by
    unfold W
    rw [Int.card_Icc]
    by_cases he : 0 ≤ ⌊x + h⌋ + 1 - ⌈x - h⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
      push_cast
      linarith only [Int.floor_le (x + h), Int.le_ceil (x - h)]
    · rw [Int.toNat_of_nonpos (le_of_not_ge he), Nat.cast_zero]
      positivity
  have hzero (a : ℤ) (ha : a ∉ W) : f a = 0 := by
    by_contra hne
    have h₁ := abs_le.mp (support a hne)
    apply ha
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  rw [tsum_eq_sum hzero]
  refine (Finset.sum_le_sum (s := W) (fun a _ => bound a)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _

/-- Accumulated time for a single price over the physical interval (u,v]. -/
def atPrice (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (h u v : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioc u v, {y : ℝ | Contact n t y.toNNReal A B a h}.indicator
    (fun _ => (1 : ℝ≥0∞)) z

/-- J_{<r} for r = t − s, since earlier ages have physical cut time above s. -/
def earlier (n : Counts) (t s : Time) (A B : Sources) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, atPrice n t A B a h s t

lemma earlier_zero (n : Counts) (t : Time) (A B : Sources) (h : ℝ) :
    earlier n t 0 A B h = contactTime n t A B h := rfl

lemma earlier_le (n : Counts) (t s : Time) (A B : Sources) (h : ℝ) :
    earlier n t s A B h ≤ contactTime n t A B h :=
  tsum_le_tsum fun _ =>
    lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_nonneg s))

/-- The price centre uses the entire record and stays the same throughout
the interval. In particular the final R units of age cost at most (2h+1)R. -/
lemma interval_bound (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hh : 0 ≤ h) {u v : ℝ} (hv : v ≤ t) :
    ∑' a, atPrice n t A B a h u v ≤ ENNReal.ofReal (2 * h + 1) * ENNReal.ofReal (v - u) := by
  refine price_sum_le (classBest n t A - classBest n t B) hh _ _ ?_ ?_
  · intro a ha
    by_contra hnot
    apply ha
    apply le_bot_iff.mp
    unfold atPrice
    rw [show (⊥ : ℝ≥0∞) = ∫⁻ _z in Ioc u v, (0 : ℝ≥0∞) by simp]
    refine setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
    have hno : ¬ Contact n t z.toNNReal A B a h :=
      fun e => hnot (e.price hp hs hn (Real.toNNReal_le_iff_le_coe.mpr (hz.2.trans hv)) hA hB)
    rw [indicator_of_notMem hno]
  · intro a
    unfold atPrice
    rw [← Real.volume_Ioc, ← one_mul (volume _), ← setLIntegral_const]
    exact lintegral_mono (indicator_le fun _ _ => le_rfl)

/-- D, including t = 0. No bound on the number or size of offers. -/
lemma contactTime_le (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hh : 0 ≤ h) (t : Time) :
    contactTime n t A B h ≤ ENNReal.ofReal ((2 * h + 1) * t) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  simpa only [contactTime, atPrice, sub_zero] using interval_bound hp hs hn hA hB hh (u := 0) (v := (t : ℝ)) le_rfl

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
