/-
Le Chen. A record of the marked launches used by a route. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LineValue
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.GridRegions
public import TetrominoDeposition.Cell.FixedMeetLowerTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

abbrev Point := Tag × Time

def HasPoint (n : Counts) (b : Bits) (i : Tag) (t : Time) : Prop :=
  ring n i.1 t ∧ b (i.1, leftLim (n i.1) t) = i.2

def Splits (n : Counts) (b : Bits) (y : ℤ) (w : Set Time) (x q : ℤ) (p : Point) : Prop :=
  ∃ e l a d, Route n (marks b) 0 p.1.1 (Ioc 0 p.2) e x a ∧
    Route n (marks b) p.2 y (w ∩ Ioi p.2) l p.1.1 d ∧ q = a + d

/-- Whatever other rings occur, an ordered copy of these launches realizes the reward. -/
def Forces (S : Set Point) (y q : ℤ) : Prop :=
  ∀ (n : Counts) (b : Bits), good n → ∀ (f : Point → Time) (T : Time),
    (∀ p ∈ S, HasPoint n b p.1 (f p) ∧ f p ≤ T) →
    (∀ p ∈ S, ∀ r ∈ S, p.2 < r.2 → f p < f r) →
    (q : ℝ) ≤ Endgame.height n b T y 0

variable {n : Counts} {b : Bits} {y x q : ℤ} {s t : Time}

lemma le_flat (hn : good n) {l : List ℤ} (h : Route n (marks b) 0 y (Ioc 0 t) l x q) :
    (q : ℝ) ≤ Endgame.height n b t y 0 := by
  have e := (profile_max (b := marks b) (s := 0) (t := t) (y := y) hn 0).2
    (mem_image_of_mem (offer 0) (show (l,x,q) ∈ routes n (marks b) 0 t y from h))
  simpa only [Endgame.height,offer,Pi.zero_apply,zero_add] using e

lemma flat_nonneg (hn : good n) (b : Bits) (t : Time) (y : ℤ) :
    0 ≤ Endgame.height n b t y 0 := by
  obtain ⟨l,q,h,hq⟩ := self_route (flow_answer reads_raise hn (marks b) 0 0 t y)
  exact (show (0:ℝ) ≤ q by exact_mod_cast hq).trans (le_flat hn h)

lemma through_launch {e : Bool} {c : ℤ} {T : Time} (hn : good n)
    (hp : HasPoint n b (y,e) t) (hst : s < t) (ht : t ≤ T)
    (hc : c ∈ readers (cell e)) :
    Endgame.height n b s (y+c) 0 + (weight (cell e) 0 c : ℝ) ≤
      Endgame.height n b T y 0 := by
  let p : ParentHistory := ((n,b),fun _ => false)
  have h := (add_le_add_left (line_prior (p:=p) hn 0 (y+c) hst)
    (if c = 0 then (1:ℝ) else 0)).trans (line_offer (p:=p) hn hp.1 hp.2 0 hc)
  have h' := h.trans (line_mono (p:=p) hn 0 y ht)
  have hz : initialLine 0 = 0 := by ext i; simp [initialLine]
  simpa [lineValue, hz, Endgame.height, p, (cell_data e).2.2 c hc,
    Pi.zero_def] using h'

lemma before_last {S : Set Point} (hs : S.Finite) {f : Point → Time}
    (ht : 0 < t) (h : ∀ p ∈ S, f p < t) :
    ∃ s < t, ∀ p ∈ S, f p ≤ s := by
  by_cases he : S.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hs.exists_maximalFor f S he
    exact ⟨f p,h p hp,fun r hr => le_of_not_gt fun hl => hl.not_ge (hmax hr hl.le)⟩
  · exact ⟨0,ht,fun p hp => (he ⟨p,hp⟩).elim⟩

end TetrominoDeposition.Cell.MeetBound
