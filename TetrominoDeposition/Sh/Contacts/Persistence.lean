/-
Le Chen. T:sh-order. Earlier contacts and the cumulative factor under a redraw.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Redraw
public import TetrominoDeposition.Sh.Contacts.Time

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n m : Counts} {r s t : Time} {d h H : ℝ} {A B : Sources} {a : ℤ}

lemma SamePrefix.total_le (e : SamePrefix n m s t)
    (hd : ∀ i, continuation n s i ≤ continuation m s i + d) (A B : Sources) (a i : ℤ) :
    total n t s A B a i ≤ total m t s A B a i + (d : WithBot ℝ) := by
  unfold total
  rw [e.priced_eq]
  dsimp only
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (hd i)) _

lemma Contact.mono (e : Contact n t s A B a h) (hH : h ≤ H) :
    Contact n t s A B a H := by
  obtain ⟨i, hi, hu⟩ := e
  exact ⟨i, hi, fun k => ⟨(hu k).1.trans (add_le_add_right (WithBot.coe_le_coe.mpr hH) _),
    (hu k).2.trans (add_le_add_right (WithBot.coe_le_coe.mpr hH) _)⟩⟩

/-- A comparison at the observation propagates to every earlier age
and every price. The same pair works, including a tie on the left. -/
lemma SamePrefix.contact (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (hrs : r ≤ s) (hst : s ≤ t)
    (he : Contact n t s A B a h) : Contact m t s A B a H := by
  have hφ := e.continuation_abs hp hs hn hm hd hrs hst
  have pre := e.sub hrs le_rfl
  have up := pre.total_le (d := d)
    (fun j => by linarith only [(abs_le.mp (hφ j)).1]) A B a
  have down := pre.symm.total_le (d := d)
    (fun j => by linarith only [(abs_le.mp (hφ j)).2]) A B a
  have comp (i k : ℤ) (hu : total n t s A B a k ≤ total n t s A B a i + (h : WithBot ℝ)) :
      total m t s A B a k ≤ total m t s A B a i + (H : WithBot ℝ) := by
    refine (down k).trans ((add_le_add_left (hu.trans (add_le_add_left (up i) _)) _).trans ?_)
    simp only [add_assoc, ← WithBot.coe_add]
    exact add_le_add_right (WithBot.coe_le_coe.mpr (by linarith only [hH])) _
  obtain ⟨i, hi, hu⟩ := he
  change opposite (priced n t s A B a i) (priced n t s A B a (i + 1)) at hi
  rw [pre.priced_eq] at hi
  exact ⟨i, hi, fun k => ⟨comp i k (hu k).1, comp _ k (hu k).2⟩⟩

lemma earlier_mono (n : Counts) (t r : Time) (A B : Sources) (hH : h ≤ H) :
    earlier n t r A B h ≤ earlier n t r A B H :=
  tsum_le_tsum fun _ => lintegral_mono (indicator_le_indicator_of_subset
    (fun _ he => Contact.mono he hH) bot_le)

lemma contactTime_mono (n : Counts) (t : Time) (A B : Sources) (hH : h ≤ H) :
    contactTime n t A B h ≤ contactTime n t A B H :=
  earlier_mono n t 0 A B hH

lemma SamePrefix.earlier_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (A B : Sources) :
    earlier n t r A B h ≤ earlier m t r A B H := by
  refine tsum_le_tsum fun a => setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
  have hrz : r ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal z ((NNReal.coe_nonneg r).trans hz.1.le)]
    exact hz.1.le
  have hzt := Real.toNNReal_le_iff_le_coe.mpr hz.2
  by_cases he : Contact n t z.toNNReal A B a h
  · rw [indicator_of_mem he, indicator_of_mem (e.contact hp hs hn hm hd hH hrz hzt he)]
  · rw [indicator_of_notMem he]
    exact bot_le

/-- The old indicator times the old earlier power is bounded by the new
integrand, including the order-one case where the exponent is zero. -/
lemma SamePrefix.weight_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (hrt : r ≤ t) (A B : Sources) (a : ℤ) (k : ℕ) :
    {s | Contact n t s A B a h}.indicator (fun s => earlier n t s A B h ^ k) r ≤
      {s | Contact m t s A B a H}.indicator (fun s => earlier m t s A B H ^ k) r := by
  by_cases he : Contact n t r A B a h
  · rw [indicator_of_mem he, indicator_of_mem (e.contact hp hs hn hm hd hH le_rfl hrt he)]
    exact pow_le_pow_left₀ bot_le (e.earlier_le hp hs hn hm hd hH A B) k
  · rw [indicator_of_notMem he]
    exact bot_le

end TetrominoDeposition.Sh.Contacts
