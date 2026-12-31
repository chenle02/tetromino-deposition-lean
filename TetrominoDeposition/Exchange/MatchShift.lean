/-
Le Chen. The arrays on the two windows. If every best path of one system into (or out of)
the window meets every best path of the other where both see the same clocks from there on,
the arrays differ by one real constant. Book, Chapter 16, the end of the proof of P:tt-match.
-/
module

public import TetrominoDeposition.Exchange.MatchArrays
public import TetrominoDeposition.Exchange.MatchTrade
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells CuttingPlanarity

variable {s t : System} {J : Bool} {V : Set ℤ} {u w : ℝ}

/-- p is a best arrival of the class J at the site i and the relative time -u. -/
def BestEntry (s : System) (u : ℝ) (J : Bool) (i : ℤ) (c : ℝ) (p : History) : Prop :=
  Windows.Offered s J p.start c ∧ Windows.Seg s (-s.cut.1) (-u) p.start i p ∧
    s.arrival u J i = ((c+p.reward:ℝ):WithBot ℝ)

/-- p is a best continuation from the site i at the relative time w. -/
def BestExit (s : System) (w : ℝ) (i : ℤ) (p : History) : Prop :=
  Windows.Seg s w s.rest i p.finish p ∧ s.exit w i = ((p.reward:ℝ):WithBot ℝ)

theorem entry_shift (hs : s.Admissible) (ht : t.Admissible) (hu : 0 ≤ u)
    (us : u ≤ s.cut.1) (ut : u ≤ t.cut.1) (hf : ∀ i ∈ V, s.arrival u J i ≠ ⊥)
    (hg : ∀ i ∈ V, t.arrival u J i ≠ ⊥)
    (hm : ∀ i ∈ V, ∀ j ∈ V, ∀ c c' p q, BestEntry s u J i c p → BestEntry t u J j c' q →
      ∃ d, p.MeetsAt q none d ∧ SeesSame s.axis t.axis p d p.last ∧
        SeesSame s.axis t.axis q d q.last) :
    ∃ a : ℝ, ∀ i ∈ V, t.arrival u J i = s.arrival u J i + (a : WithBot ℝ) := by
  refine shift_of_exchange hf hg fun i hi j hj => ?_
  obtain ⟨x,c,p,ho,hp,he⟩ := Windows.arrival_attained hs hu us (hf i hi)
  obtain ⟨y,c',q,ho',hq,he'⟩ := Windows.arrival_attained ht hu ut (hg j hj)
  obtain ⟨hp,rfl,rfl⟩ := hp
  obtain ⟨hq,rfl,rfl⟩ := hq
  obtain ⟨d,h1,h2,h3⟩ := hm _ hi _ hj c c' p q ⟨ho,⟨hp,rfl,rfl⟩,he⟩ ⟨ho',⟨hq,rfl,rfl⟩,he'⟩
  obtain ⟨p',q',k1,k2,k3⟩ := trade_after (cutting _) (cutting _) hp.1 hq.1
    (hp.2.2.trans hq.2.2.symm) h1 h2 h3
  rw [site_initial hp.1,hp.2.1,hp.2.2] at k1
  rw [site_initial hq.1,hq.2.1,hq.2.2] at k2
  have l1 := Windows.le_arrival hs hu us ho k1
  have l2 := Windows.le_arrival ht hu ut ho' k2
  rw [hq.2.2] at l1
  rw [hp.2.2] at l2
  have f1 : p.finish = p.site (before (-u)) := congrArg p.site hp.2.2
  have f2 : q.finish = q.site (before (-u)) := congrArg q.site hq.2.2
  rw [he,he',f1,f2]
  refine le_trans (le_of_eq ?_) (add_le_add l1 l2)
  rw [← WithBot.coe_add,← WithBot.coe_add]
  congr 1
  linarith

theorem exit_shift (hs : s.Admissible) (ht : t.Admissible) (ws : -s.cut.1 ≤ w)
    (ws' : w ≤ s.rest) (wt : -t.cut.1 ≤ w) (wt' : w ≤ t.rest)
    (hf : ∀ i ∈ V, s.exit w i ≠ ⊥) (hg : ∀ i ∈ V, t.exit w i ≠ ⊥)
    (hm : ∀ i ∈ V, ∀ j ∈ V, ∀ p q, BestExit s w i p → BestExit t w j q →
      ∃ d, p.MeetsAt q none d ∧ SeesSame s.axis t.axis p p.first d ∧
        SeesSame s.axis t.axis q q.first d) :
    ∃ a : ℝ, ∀ i ∈ V, t.exit w i = s.exit w i + (a : WithBot ℝ) := by
  refine shift_of_exchange hf hg fun i hi j hj => ?_
  obtain ⟨x,p,hp,he⟩ := Windows.exit_attained hs ws ws' (hf i hi)
  obtain ⟨y,q,hq,he'⟩ := Windows.exit_attained ht wt wt' (hg j hj)
  obtain ⟨hp,rfl,rfl⟩ := hp
  obtain ⟨hq,rfl,rfl⟩ := hq
  obtain ⟨d,h1,h2,h3⟩ := hm _ hi _ hj p q ⟨⟨hp,rfl,rfl⟩,he⟩ ⟨⟨hq,rfl,rfl⟩,he'⟩
  obtain ⟨p',q',k1,k2,k3⟩ := trade_before (cutting _) (cutting _) hp.1 hq.1
    (hp.2.1.trans hq.2.1.symm) h1 h2 h3
  rw [site_initial hq.1,hp.2.1,hp.2.2] at k1
  rw [site_initial hp.1,hq.2.1,hq.2.2] at k2
  have l1 := Windows.le_exit hs ws ws' k1
  have l2 := Windows.le_exit ht wt wt' k2
  rw [he,he']
  refine le_trans (le_of_eq ?_) (add_le_add l1 l2)
  rw [← WithBot.coe_add,← WithBot.coe_add,k3]

end TetrominoDeposition.Exchange.Match
