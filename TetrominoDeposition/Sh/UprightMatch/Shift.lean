/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchShift.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Arrays
public import TetrominoDeposition.Sh.UprightMatch.Trade
public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells CuttingPlanarity

variable {s t : System} {J : Bool} {V : Set ℤ}

lemma offered_iff {i : ℤ} {c : ℝ} : Windows.offer s J i c ↔ Exchange.Windows.Offered s J i c := by
  cases J <;> exact Iff.rfl

/-- p is a best arrival of the class J at the site i of the layer d. -/
def BestEntry (s : System) (d : Layer) (J : Bool) (i : ℤ) (c : ℝ) (p : History) : Prop :=
  Exchange.Windows.Offered s J p.start c ∧
    Endpoints s.axis none (before (-s.cut.1)) d p.start i p ∧
    arrival s d J i = ((c+pay p:ℝ):WithBot ℝ)

/-- p is a best continuation from the site i of the layer d. -/
def BestExit (s : System) (d : Layer) (i : ℤ) (p : History) : Prop :=
  Endpoints s.axis none d (before s.rest) i p.finish p ∧ exit s d i = ((pay p:ℝ):WithBot ℝ)

/-- An ordinary layer of the system. -/
def Inside (s : System) (d : Layer) : Prop :=
  IsLayer none d ∧ before (-s.cut.1) ≤ d ∧ d ≤ before s.rest

lemma best_le {X : Set ℝ} {m : WithBot ℝ} {x : ℝ} (h : Best X m) (hx : x ∈ X) :
    (x:WithBot ℝ) ≤ m := by
  rcases h with ⟨h,-⟩ | ⟨r,h,rfl⟩
  · exact absurd (h ▸ hx) (notMem_empty x)
  · exact WithBot.coe_le_coe.mpr (h.2 hx)

lemma best_mem {X : Set ℝ} {m : WithBot ℝ} (h : Best X m) (hm : m ≠ ⊥) :
    ∃ x ∈ X, m = (x:WithBot ℝ) := by
  rcases h with ⟨-,h⟩ | ⟨r,h,e⟩
  · exact absurd h hm
  · exact ⟨r,h.1,e⟩

lemma le_arrival (hs : Able s) {d : Layer} (hd : Inside s d) {i j : ℤ} {c : ℝ} {p : History}
    (ho : Exchange.Windows.Offered s J i c)
    (hp : Endpoints s.axis none (before (-s.cut.1)) d i j p) :
    ((c+pay p:ℝ):WithBot ℝ) ≤ arrival s d J j :=
  best_le (hs.entry d hd.1 hd.2.1 hd.2.2 J j)
    ⟨p,c,hp.1,offered_iff.mpr (by rw [hp.2.1]; exact ho),hp.2.2,rfl⟩

lemma arrival_attained (hs : Able s) {d : Layer} (hd : Inside s d) {i : ℤ}
    (h : arrival s d J i ≠ ⊥) : ∃ c p, BestEntry s d J i c p := by
  obtain ⟨x,⟨p,c,hp,ho,rfl,rfl⟩,e⟩ := best_mem (hs.entry d hd.1 hd.2.1 hd.2.2 J i) h
  exact ⟨c,p,offered_iff.mp ho,⟨hp,rfl,rfl⟩,e⟩

lemma le_exit (hs : Able s) {d : Layer} (hd : Inside s d) {i j : ℤ} {p : History}
    (hp : Endpoints s.axis none d (before s.rest) i j p) :
    ((pay p:ℝ):WithBot ℝ) ≤ exit s d i :=
  best_le (hs.leave d hd.1 hd.2.1 hd.2.2 i) ⟨p,hp.1,hp.2.1,rfl⟩

lemma exit_attained (hs : Able s) {d : Layer} (hd : Inside s d) {i : ℤ}
    (h : exit s d i ≠ ⊥) : ∃ p, BestExit s d i p := by
  obtain ⟨x,⟨p,hp,rfl,rfl⟩,e⟩ := best_mem (hs.leave d hd.1 hd.2.1 hd.2.2 i) h
  exact ⟨p,⟨hp,rfl,rfl⟩,e⟩

theorem entry_shift (hs : Able s) (ht : Able t) {l : Layer} (us : Inside s l)
    (ut : Inside t l) (hf : ∀ i ∈ V, arrival s l J i ≠ ⊥)
    (hg : ∀ i ∈ V, arrival t l J i ≠ ⊥)
    (hm : ∀ i ∈ V, ∀ j ∈ V, ∀ c c' p q, BestEntry s l J i c p → BestEntry t l J j c' q →
      ∃ d, p.MeetsAt q none d ∧ SeesSame s.axis t.axis p d p.last ∧
        SeesSame s.axis t.axis q d q.last) :
    ∃ a : ℝ, ∀ i ∈ V, arrival t l J i = arrival s l J i + (a : WithBot ℝ) := by
  refine shift_of_exchange hf hg fun i hi j hj => ?_
  obtain ⟨c,p,bp⟩ := arrival_attained hs us (hf i hi)
  obtain ⟨c',q,bq⟩ := arrival_attained ht ut (hg j hj)
  obtain ⟨d,h1,h2,h3⟩ := hm _ hi _ hj c c' p q bp bq
  obtain ⟨ho,⟨hp,-,rfl⟩,he⟩ := bp
  obtain ⟨ho',⟨hq,-,rfl⟩,he'⟩ := bq
  obtain ⟨p',q',k1,k2,k3⟩ := trade_after (cutting _) (cutting _) hp.1 hq.1
    (hp.2.2.trans hq.2.2.symm) h1 h2 h3
  rw [site_initial hp.1,hp.2.1,hp.2.2] at k1
  rw [site_initial hq.1,hq.2.1,hq.2.2] at k2
  have l1 := le_arrival hs us ho k1
  have l2 := le_arrival ht ut ho' k2
  have f1 : p.finish = p.site l := congrArg p.site hp.2.2
  have f2 : q.finish = q.site l := congrArg q.site hq.2.2
  rw [hq.2.2] at l1
  rw [hp.2.2] at l2
  rw [he,he',f1,f2]
  refine le_trans (le_of_eq ?_) (add_le_add l1 l2)
  rw [← WithBot.coe_add,← WithBot.coe_add]
  congr 1
  linarith

theorem exit_shift (hs : Able s) (ht : Able t) {l : Layer} (us : Inside s l)
    (ut : Inside t l) (hf : ∀ i ∈ V, exit s l i ≠ ⊥) (hg : ∀ i ∈ V, exit t l i ≠ ⊥)
    (hm : ∀ i ∈ V, ∀ j ∈ V, ∀ p q, BestExit s l i p → BestExit t l j q →
      ∃ d, p.MeetsAt q none d ∧ SeesSame s.axis t.axis p p.first d ∧
        SeesSame s.axis t.axis q q.first d) :
    ∃ a : ℝ, ∀ i ∈ V, exit t l i = exit s l i + (a : WithBot ℝ) := by
  refine shift_of_exchange hf hg fun i hi j hj => ?_
  obtain ⟨p,bp⟩ := exit_attained hs us (hf i hi)
  obtain ⟨q,bq⟩ := exit_attained ht ut (hg j hj)
  obtain ⟨d,h1,h2,h3⟩ := hm _ hi _ hj p q bp bq
  obtain ⟨⟨hp,rfl,-⟩,he⟩ := bp
  obtain ⟨⟨hq,rfl,-⟩,he'⟩ := bq
  obtain ⟨p',q',k1,k2,k3⟩ := trade_before (cutting _) (cutting _) hp.1 hq.1
    (hp.2.1.trans hq.2.1.symm) h1 h2 h3
  rw [site_initial hq.1,hp.2.1,hp.2.2] at k1
  rw [site_initial hp.1,hq.2.1,hq.2.2] at k2
  have l1 := le_exit hs us k1
  have l2 := le_exit ht ut k2
  rw [he,he']
  refine le_trans (le_of_eq ?_) (add_le_add l1 l2)
  rw [← WithBot.coe_add,← WithBot.coe_add,k3]

end TetrominoDeposition.Sh.Upright.MatchPort
