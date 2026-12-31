/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.DoubleCharge
public import TetrominoDeposition.Cell.DiscardedRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

def discardIndex (T : Time) (n : Counts) (K : Bits) (z : Slot) : Slot :=
  slotAt (portion false n K) z.1 (stamp (candidates n) T z)

lemma chronology.discard_time (h : chronology Λ r T n J) (hn : good n) (hz : z ∈ J)
    (hk : K z = false) :
    let m := portion false n K
    let q := discardIndex T n K z
    q.2 ∈ Finset.Ico (m z.1 r) (m z.1 T) ∧
      stamp m T q = stamp (candidates n) T z := by
  intro m q
  have hm := (portion_good hn false K).1
  obtain ⟨ht,ha,he⟩ := h.time hn hz
  have hr : ring m z.1 (stamp (candidates n) T z) :=
    (stream_ring (candidates_good hn).1 K false).mpr ⟨ha,by
      change K (slotAt (candidates n) z.1 _) = false
      rw [he,hk]⟩
  obtain ⟨hb,hc⟩ := arrival_of_ring hm hr ht.2
  exact ⟨Finset.mem_Ico.mpr ⟨(hm z.1).2.1.le_leftLim ht.1,hb⟩,hc⟩

lemma chronology.entry_ge (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (hk : K z = false) (hc : slotEligible u r T p K z = true) :
    1 ≤ entryBill u r T (maskedHistory p K true,maskedHistory p K false)
      (discardIndex T p.1.1 K z) := by
  let m := portion false p.1.1 K
  let q := discardIndex T p.1.1 K z
  let O := maskedHistory p K true
  obtain ⟨hm,ht⟩ := h.discard_time hp hz hk
  change 1 ≤ if q.2 ∈ Finset.Ico (m z.1 r) (m z.1 T) then
    nearLabels u r T O (stamp m T q) z.1 else 0
  rw [ite_eq_left hm,ht]
  exact eligible_label (masked_good (p:=p) hp K true) (h.time hp hz).1.2 hc

lemma chronology.discard_inj (h : chronology Λ r T n J) (hn : good n)
    {F : Finset Slot} (hf : ∀ z ∈ F, z ∈ J ∧ K z = false) :
    InjOn (discardIndex T n K) (F : Set Slot) := by
  intro a ha b hb he
  obtain ⟨ha,hka⟩ := hf a ha
  obtain ⟨hb,hkb⟩ := hf b hb
  apply stamp_injective (candidates_good hn).1 ((h.1 a).mp ha).2.2 ((h.1 b).mp hb).2.2
  rw [← (h.discard_time hn ha hka).2,← (h.discard_time hn hb hkb).2,he]

end TetrominoDeposition.Cell
