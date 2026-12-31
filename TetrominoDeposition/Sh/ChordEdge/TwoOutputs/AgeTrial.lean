/-
Le Chen. B4, comparing two old heights to a common output on the later slab. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeDrift
public import TetrominoDeposition.Sh.ChordEdge.JoiningTarget
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.LaterWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

namespace Trial

variable {n : Counts} {b : Marks} {a t : Time} {i j : ℤ} {L : ℝ}

/-- The fresh interval offers at least L from i to zero. -/
def offer (t : Time) (i : ℤ) (L : ℝ) : Set Catalogue :=
  {R | ∃ q : ℤ, (i,q) ∈ tested R 0 (initialWindow t) .output ∧ L ≤ q}

lemma offer_meas (t : Time) (i : ℤ) (L : ℝ) : MeasurableSet (offer t i L) :=
  test_exists fun q => (tested_meas 0 (initialWindow t) .output (i,q)).inter (test_const (L ≤ (q:ℝ)))

lemma offer_iff (hn : good n) :
    (n,b) ∈ offer t i L ↔ ∃ q : ℤ, passage n b 0 t i 0 = ↑q ∧ L ≤ q := by
  simp only [offer,mem_ofPred_eq,tested_eq hn,choices,initialWindow,EndFixed.start,
    EndFixed.finish,zero_add]

lemma offer_resume (hn : good n) (h : resumeAt a (n,b) ∈ offer t i L) :
    ∃ q : ℤ, passage n b a (a+t) i 0 = ↑q ∧ L ≤ q := by
  obtain ⟨q,hq,hl⟩ := h
  change (i,q) ∈ tested (elapsed a n,(resumeAt a (n,b)).2) 0 (initialWindow t) .output at hq
  rw [tested_eq (elapsed_good hn a),choices_resume hn,move_initial] at hq
  exact ⟨q,by simpa [choices,spanWindow,EndFixed.start,EndFixed.finish] using hq,hl⟩

def flat (t : Time) (i : ℤ) (R : Catalogue) := (readScores R i (initialWindow t) .output 0).1

def start (t : Time) (R : Catalogue) := (readScores R 0 (initialWindow t) .output 0).2

def loss (t : Time) (Q : ℝ) (R : Catalogue) := max (Q - flat t 0 R) 0

/-- Use the larger old height on a simultaneous connection. Otherwise
use the old height at the fresh flat winner. -/
def trial (a t : Time) (i j : ℤ) (L : ℝ) (p : Catalogue × Catalogue) :=
  if p.2 ∈ offer t i L ∩ offer t j L then max (flat a i p.1) (flat a j p.1)
  else flat a (start t p.2) p.1

lemma accepted {p : Catalogue × Catalogue} (h : p.2 ∈ offer t i L ∩ offer t j L) :
    trial a t i j L p = max (flat a i p.1) (flat a j p.1) := ite_eq_left h

lemma refused {p : Catalogue × Catalogue} (h : p.2 ∉ offer t i L ∩ offer t j L) :
    trial a t i j L p = flat a (start t p.2) p.1 := ite_eq_right h

lemma flat_meas (a : Time) (i : ℤ) : Measurable (flat a i) :=
  ((observe_meas .output 0 a i).comp scores_meas).fst

lemma loss_meas (t : Time) (Q : ℝ) : Measurable (loss t Q) :=
  (measurable_const.sub (flat_meas t 0)).max measurable_const

private lemma select_meas {X : Type} [MeasurableSpace X] (f : ℤ → X → ℝ)
    (g : X → ℤ) (s r : Set X) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ r)]
    (hf : ∀ z, Measurable (f z)) (hg : Measurable g)
    (hs : MeasurableSet s) (hr : MeasurableSet r) (i j : ℤ) :
    Measurable fun p : X × X =>
      if p.2 ∈ s ∩ r then max (f i p.1) (f j p.1) else f (g p.2) p.1 := by
  have hd : Measurable fun p : X × ℤ => f p.2 p.1 :=
    measurable_from_prod_countable_left hf
  exact Measurable.ite (p := fun p : X × X => p.2 ∈ s ∩ r)
    ((hs.inter hr).preimage measurable_snd)
    (((hf i).max (hf j)).comp measurable_fst)
    (hd.comp (measurable_fst.prodMk (hg.comp measurable_snd)))

lemma trial_meas (a t : Time) (i j : ℤ) (L : ℝ) : Measurable (trial a t i j L) := by
  have hs : Measurable (start t) := ((observe_meas .output 0 t 0).comp scores_meas).snd
  exact select_meas (flat a) (start t) _ _ (flat_meas a) hs
    (offer_meas t i L) (offer_meas t j L) i j

lemma flat_past (hn : good n) (hd : exactDepth n) (a : Time) (i : ℤ) :
    flat a i (atCut a (n,b)) = lineScore n b i (initialWindow a) .output 0 := by
  have h := past_read hn hd b a
  exact congrArg (fun X : Cell.History a =>
    (X i ⟨initialWindow a,le_rfl⟩ .output 0).1) h

lemma old_join (hn : good n) (hd : exactDepth n) {q : ℤ}
    (hq : passage n b a (a+t) i 0 = ↑q) :
    flat a i (atCut a (n,b)) + q ≤ lineScore n b 0 (initialWindow (a+t)) .output 0 := by
  rw [flat_past hn hd]
  have h : leg n b a (a+t) i 0 0 q := ⟨q,hq.ge,by simp⟩
  have hh := leg.join hn (bot_le : (0:Time) ≤ a) le_self_add
    (winning_leg hn hd b (initialWindow a) i .output 0) h
  exact leg.to_output (v := initialWindow (a+t)) hh hn hd

lemma old_winner (hn : good n) (hd : exactDepth n) (a t : Time) :
    flat a (start t (resumeAt a (n,b))) (atCut a (n,b)) + flat t 0 (resumeAt a (n,b)) ≤
      lineScore n b 0 (initialWindow (a+t)) .output 0 := by
  rw [flat_past hn hd,start,flat,future_read hn hd]
  have h := later_win hn hd b a t 0 .output 0
  let p := laterScores a (scores n b) 0 (initialWindow t) .output 0
  have hh : leg n b a (a+t) p.2 0 0 p.1 := by
    simpa only [EndFixed.start,EndFixed.finish,zero_add] using h
  have he := leg.join hn (bot_le : (0:Time) ≤ a) le_self_add
    (winning_leg hn hd b (initialWindow a) p.2 .output 0) hh
  exact leg.to_output (v := initialWindow (a+t)) he hn hd

/-- Both branches have the same shortfall charge. It is enough to use
the negative part of the fresh score centred at Q. -/
lemma comparison (hn : good n) (hd : exactDepth n) (a t : Time) (i j : ℤ)
    (Q D : ℝ) (hD : 0 ≤ D) :
    0 ≤ trial a t i j (Q-D) (cutPair a (n,b)) ∧
    trial a t i j (Q-D) (cutPair a (n,b)) ≤
      lineScore n b 0 (initialWindow (a+t)) .output 0 + loss t Q (resumeAt a (n,b)) + D - Q := by
  have hn₀ (z : ℤ) : 0 ≤ flat a z (atCut a (n,b)) := by
    rw [flat_past hn hd]
    exact lineScore_nonneg hn hd
  have hl : 0 ≤ loss t Q (resumeAt a (n,b)) := le_max_right _ _
  have ho (z : ℤ) (hz : resumeAt a (n,b) ∈ offer t z (Q-D)) :
      flat a z (atCut a (n,b)) ≤
        lineScore n b 0 (initialWindow (a+t)) .output 0 + loss t Q (resumeAt a (n,b)) + D - Q := by
    obtain ⟨q,hq,hq'⟩ := offer_resume hn hz
    linarith only [old_join hn hd hq,hq',hl]
  by_cases he : resumeAt a (n,b) ∈ offer t i (Q-D) ∩ offer t j (Q-D)
  · rw [accepted (p := cutPair a (n,b)) he]
    exact ⟨(hn₀ i).trans (le_max_left _ _),max_le (ho i he.1) (ho j he.2)⟩
  · rw [refused (p := cutPair a (n,b)) he]
    refine ⟨hn₀ _,?_⟩
    have le : Q - flat t 0 (resumeAt a (n,b)) ≤ loss t Q (resumeAt a (n,b)) :=
      le_max_left _ _
    simp only [cutPair]
    linarith only [old_winner (b := b) hn hd a t,le,hD]

end Trial

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
