/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/MeetPaths.lean for the bar
with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.FixedMeetLower.Sample
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell Cell.MeetBound

/-- The flat height, the best score of all paths to y at time t. -/
def flat (n : Counts) (t : Time) (y : ℤ) : ℝ := run (3/4) n full 0 0 t y

/-- Some flat winner to y starts farther than r from y. -/
def stray (n : Counts) (t : Time) (y : ℤ) (r : ℝ) : Prop :=
  ∃ (x : ℤ) (cs : List ℤ) (q : ℤ), Route n (marks full) 0 y (Ioc 0 t) cs x q ∧
    reward (3/4) cs = flat n t y ∧ r < |(x : ℝ) - y|

variable {n : Counts} {s t : Time} {w : Set Time} {x x' y z q q' : ℤ} {k k' : ℝ} {cs : List ℤ}
  {p : Point}

lemma pay_nonneg (cs : List ℤ) : 0 ≤ reward (3/4) cs :=
  (show (0:ℝ) ≤ 3/4 * cs.length by positivity).trans
    (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).1

lemma pay_le_flat (hn : good n) (h : Route n (marks full) 0 y (Ioc 0 t) cs x q) :
    reward (3/4) cs ≤ flat n t y :=
  (run_max (ρ := (3/4)) (b := full) hn 0).2
    ⟨x, _, cs, ⟨⟨q, h⟩, rfl⟩, by rw [Pi.zero_apply, zero_add]⟩

lemma flat_winner (hn : good n) (t : Time) (y : ℤ) : ∃ (x : ℤ) (cs : List ℤ) (q : ℤ),
    Route n (marks full) 0 y (Ioc 0 t) cs x q ∧ reward (3/4) cs = flat n t y := by
  obtain ⟨x, _, cs, ⟨⟨q, h⟩, rfl⟩, e⟩ :=
    (run_max (ρ := (3/4)) (b := full) (s := 0) (t := t) (y := y) hn 0).1
  exact ⟨x, cs, q, h, by rw [flat, e, Pi.zero_apply, zero_add]⟩

lemma flat_nonneg (hn : good n) (t : Time) (y : ℤ) : 0 ≤ flat n t y := by
  obtain ⟨x, cs, q, -, e⟩ := flat_winner hn t y
  exact e ▸ pay_nonneg cs

lemma flat_mono (hn : good n) (y : ℤ) : Monotone fun t => flat n t y := by
  intro s t hst
  obtain ⟨cs, q, h, -⟩ := self_route (flow_answer reads_raise hn (marks full) s 0 t y)
  have he := (run_max (ρ := (3/4)) (b := full) hn (run (3/4) n full 0 0 s)).2 ⟨y, _, cs, ⟨⟨q, h⟩, rfl⟩, rfl⟩
  change flow (step (3/4)) n (marks full) 0 0 s y ≤ flow (step (3/4)) n (marks full) 0 0 t y
  rw [flow_comp (reads_step (3/4)) hn _ _ (show (0 : Time) ≤ s from bot_le) hst]
  refine le_trans ?_ he
  exact le_add_of_nonneg_right (pay_nonneg cs)

/-- A ring at y pays one for a stay and 3/4 for a nonzero offset. -/
lemma through_ring {e : Bool} {c : ℤ} {T : Time} (hn : good n) (hp : HasPoint n full (y, e) t)
    (hst : s < t) (ht : t ≤ T) (hc : c ∈ readers (cell e)) :
    flat n s (y + c) + reward (3/4) [c] ≤ flat n T y := by
  obtain rfl : true = e := hp.2
  have hj := (flow_solution (reads_step (3/4)) hn (marks full) 0 0).2.2.2 t hp.1.1 y (cell true)
    ⟨hp.1, rfl⟩ 0 (by simp [(cell_data true).1])
  rw [add_zero] at hj
  have hl : flat n s (y + c) ≤ leftLim (fun r => flow (step (3/4)) n (marks full) 0 0 r (y + c)) t :=
    (flat_mono hn (y + c)).le_leftLim hst
  refine le_trans ?_ (flat_mono hn y ht)
  change _ ≤ flow (step (3/4)) n (marks full) 0 0 t y
  rw [hj, step_cell]
  rw [(cell_data true).2.1] at hc
  simp only [ite_true, Finset.mem_insert, Finset.mem_singleton] at hc
  simp only [ite_true]
  rcases hc with rfl | rfl | rfl
  · rw [show reward (3/4) [-1] = 3/4 by norm_num [reward]]
    exact (add_le_add_left hl (3/4)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [show reward (3/4) [0] = 1 by norm_num [reward]]
    exact (add_le_add_left hl 1).trans (le_max_left _ _)
  · rw [show reward (3/4) [1] = 3/4 by norm_num [reward]]
    exact (add_le_add_left hl (3/4)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The path passes the ring p. The earlier piece includes it. -/
def Passes (n : Counts) (y : ℤ) (w : Set Time) (x : ℤ) (k : ℝ) (p : Point) : Prop :=
  ∃ e l a d, Route n (marks full) 0 p.1.1 (Ioc 0 p.2) e x a ∧
    Route n (marks full) p.2 y (w ∩ Ioi p.2) l p.1.1 d ∧ k = reward (3/4) e + reward (3/4) l

/-- Whatever other rings occur, an ordered copy of these rings gives the height k. -/
def Yields (S : Set Point) (y : ℤ) (k : ℝ) : Prop :=
  ∀ n : Counts, good n → ∀ (f : Point → Time) (T : Time),
    (∀ p ∈ S, HasPoint n full p.1 (f p) ∧ f p ≤ T) →
    (∀ p ∈ S, ∀ r ∈ S, p.2 < r.2 → f p < f r) → (k : ℝ) ≤ flat n T y

lemma add_yield {S : Set Point} (hs : S.Finite) {e : Bool} {u : Time} {c : ℤ}
    (ht : ∀ p ∈ S, p.2 < u) (hc : c ∈ readers (cell e)) (hf : Yields S (y + c) k) :
    Yields (insert ((y, e), u) S) y (reward (3/4) [c] + k) := by
  intro n hn f T hits ord
  let p : Point := ((y, e), u)
  have hh := hits p (mem_insert _ _)
  obtain ⟨s, hsu, hb⟩ := before_last (f := f) hs hh.1.1.1 (fun r hr =>
    ord r (.inr hr) p (mem_insert _ _) (ht r hr))
  have h := hf n hn f s (fun r hr => ⟨(hits r (.inr hr)).1, hb r hr⟩)
    (fun i hi j hj => ord i (.inr hi) j (.inr hj))
  rw [add_comm]
  exact (add_le_add_left h (reward (3/4) [c])).trans (through_ring hn hh.1 hsu hh.2 hc)

def Marked (n : Counts) (w : Set Time) (y x : ℤ) (k : ℝ) (S : Set Point) : Prop :=
  S.Finite ∧ (∀ p ∈ S, p.2 ∈ w ∧ HasPoint n full p.1 p.2 ∧ Passes n y w x k p) ∧ Yields S y k

/-- The rings of a path. The recursive right endpoint is open. -/
lemma rings (h : Route n (marks full) 0 y w cs x q) (left : w ⊆ Ioi 0)
    (down : ∀ t ∈ w, Ioc 0 t ⊆ w) : ∃ S, Marked n w y x (reward (3/4) cs) S := by
  have cons (c : ℤ) (l : List ℤ) : reward (3/4) (c :: l) = reward (3/4) [c] + reward (3/4) l :=
    reward_append _ [c] l
  induction h with
  | stop no =>
    refine ⟨∅, finite_empty, by simp, ?_⟩
    intro n hn f T _ _
    simpa [reward] using flat_nonneg hn T _
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    obtain ⟨hj, _⟩ := fits_launch (cell_fit full) fire hit read
    rw [Finset.mem_singleton] at hj
    have hy := sub_eq_zero.mp hj
    subst y
    let e := full (i, leftLim (n i) u)
    have hg : cell e = g := fire.2
    subst g
    obtain ⟨S, hs, hm, hf⟩ := ih (fun _ h => h.1)
      (fun _ h _ hv => ⟨hv.1, hv.2.trans_lt h.2⟩)
    rw [cons]
    refine ⟨insert ((i, e), u) S, hs.insert _, ?_, add_yield hs (fun p hp => (hm p hp).1.2) read hf⟩
    rintro p (rfl | hp)
    · have h₁ := Route.step (n := n) (b := marks full) (s := 0) (x := i) (w := Ioc 0 u)
        ⟨left hu, le_rfl⟩ fire hit (fun _ h _ => h.2) read tail
      have h₂ : Route n (marks full) u i (w ∩ Ioi u) [] i 0 :=
        .stop fun t ht h => ht.2.not_ge (last t ht.1 h)
      exact ⟨hu, ⟨fire.1, rfl⟩, c :: rest, [], _, 0, h₁, h₂, by rw [← cons]; simp [reward]⟩
    · obtain ⟨hv, hh, l, r, a, d, he, hl, hq⟩ := hm p hp
      have hlt : p.2 < u := hv.2
      have hi : Ioo 0 u ∩ Ioi p.2 = Ioo p.2 u := by
        ext t
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hv.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hi] at hl
      refine ⟨down u hu ⟨hv.1, hlt.le⟩, hh, l, c :: r, a, _, he,
        .step ⟨hu, hlt⟩ fire hit (fun _ h => last _ h.1) read hl, ?_⟩
      rw [cons c r, hq]; ring

lemma passes_end (h : Passes n y (Ioc 0 t) x k p) :
    ∃ e l a d, Route n (marks full) 0 p.1.1 (Ioc 0 p.2) e x a ∧
      Route n (marks full) p.2 y (Ioc p.2 t) l p.1.1 d ∧ k = reward (3/4) e + reward (3/4) l := by
  have he : Ioc 0 t ∩ Ioi p.2 = Ioc p.2 t := by
    ext r
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨bot_le.trans_lt h.1, h.2⟩, h.1⟩⟩
  unfold Passes at h
  rwa [he] at h

/-- At a shared ring both crossed paths are winners. -/
lemma exchange (hn : good n) (ht : p.2 ≤ t) (h : Passes n y (Ioc 0 t) x k p)
    (h' : Passes n z (Ioc 0 t) x' k' p) (eq : (k : ℝ) = flat n t y) (eq' : (k' : ℝ) = flat n t z)
    {r : ℝ} (no : ¬stray n t z r) : |(x : ℝ) - z| ≤ r := by
  obtain ⟨e, l, a, d, he, hl, rfl⟩ := passes_end h
  obtain ⟨e', l', a', d', he', hl', rfl⟩ := passes_end h'
  have h₁ := pay_le_flat hn (join_route bot_le ht hl he')
  have h₂ := join_route bot_le ht hl' he
  have h₃ := pay_le_flat hn h₂
  rw [reward_append] at h₁ h₃
  by_contra hbad
  refine no ⟨x, l' ++ e, _, h₂, ?_, not_le.mp hbad⟩
  rw [reward_append]
  linarith

/-- The rings of a winner whose score exceeds a. -/
def Good (n : Counts) (t : Time) (y : ℤ) (a : ℝ) (S : Set Point) : Prop :=
  ∃ x k, Marked n (Ioc 0 t) y x k S ∧ a < (k : ℝ) ∧ (k : ℝ) = flat n t y

lemma witness (hn : good n) {a r : ℝ} (hi : a < flat n t y) (no : ¬stray n t y r) :
    ∃ S x k, Marked n (Ioc 0 t) y x k S ∧ a < (k : ℝ) ∧ (k : ℝ) = flat n t y ∧
      |(x : ℝ) - y| ≤ r := by
  obtain ⟨x, cs, q, hp, eq⟩ := flat_winner hn t y
  obtain ⟨S, hS⟩ := rings hp (fun _ h => h.1) (fun _ h _ hv => ⟨hv.1, hv.2.trans h.2⟩)
  exact ⟨S, x, _, hS, hi.trans_eq eq.symm, eq, not_lt.mp fun h => no ⟨x, cs, q, hp, eq, h⟩⟩

/-- Without a common start the two winners use disjoint rings. -/
lemma disjoint_winners (hn : good n) (m : ℕ) {a : ℝ} (hi : a < flat n t 0) (hj : a < flat n t m)
    (no : ¬stray n t 0 (((m : ℝ) - 1) / 2)) (no' : ¬stray n t m (((m : ℝ) - 1) / 2)) :
    ∃ S U, Good n t 0 a S ∧ Good n t m a U ∧ Disjoint S U := by
  obtain ⟨S, x, k, hS, hq, eq, hx⟩ := witness hn hi no
  obtain ⟨U, x', k', hU, hq', eq', _⟩ := witness hn hj no'
  refine ⟨S, U, ⟨x, k, hS, hq, eq⟩, ⟨x', k', hU, hq', eq'⟩, Set.disjoint_left.mpr ?_⟩
  intro p hp hu
  have H := hS.2.1 p hp
  have hh := exchange hn H.1.2 H.2.2 (hU.2.1 p hu).2.2 eq eq' no'
  simp only [Int.cast_zero, Int.cast_natCast, abs_le] at hx hh
  linarith

end TetrominoDeposition.Sh.Upright.Inverse
