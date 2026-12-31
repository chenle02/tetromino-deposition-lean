/-
Le Chen. I5. Replay a route up to its first affected launch and then wait. Book, Chapter
20. Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Sh.Words

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Replay

open Graphical IntegerContacts

variable {n m : Counts} {q r : Time} {S : Set ℤ} {φ : ℤ → ℝ} {L : ℝ}
  {w : Set Time} {i x p : ℤ} {cs : List ℤ}

/-- At full marks a launch covers only its own site. -/
lemma cover_ring {u : Time} : cover n (Cell.marks full) i u ↔ ring n i u := by
  constructor
  · rintro ⟨a, g, hf, hi⟩
    have hg : g = Cell.cell true := hf.2.symm
    rw [hg, (Cell.cell_data true).1, Finset.mem_singleton] at hi
    rw [show i = a by omega]
    exact hf.1
  · intro h
    refine ⟨i, Cell.cell true, ⟨h, rfl⟩, ?_⟩
    rw [(Cell.cell_data true).1, sub_self]
    exact Finset.mem_singleton_self 0

private lemma reward_nonneg (cs : List ℤ) : 0 ≤ reward (3/4) cs :=
  (show (0 : ℝ) ≤ 3/4 * cs.length by positivity).trans
    (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).1

private lemma reward_step (c : ℤ) (cs : List ℤ) :
    reward (3/4) (c :: cs) = reward (3/4) [c] + reward (3/4) cs :=
  reward_append (3/4) [c] cs

/-- A route of k launches is a chain of k launches. -/
lemma route_chain (h : Route n (Cell.marks full) q i w cs x p) : chain n q cs.length i w := by
  induction h with
  | stop => trivial
  | @step i w u a g c rest y z hu fire hit _ read _ ih =>
    have hg : g = Cell.cell true := fire.2.symm
    subst hg
    rw [(Cell.cell_data true).1, Finset.mem_singleton] at hit
    have ha : a = i := by omega
    subst ha
    rw [(Cell.cell_data true).2.1] at read
    refine ⟨u, hu, 0, by simp, by simpa using fire.1, c, ?_, by simpa using ih⟩
    simp only [ite_true, Finset.mem_insert, Finset.mem_singleton] at read
    rw [Finset.mem_Icc]
    omega

lemma chain_shorter {k l : ℕ} (hkl : k ≤ l) {s : Time} {i : ℤ} {w : Set Time}
    (h : chain n s l i w) : chain n s k i w := by
  induction k generalizing l i w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    obtain ⟨u, hu, j, hj, hr, c, hc, h⟩ := h
    exact ⟨u, hu, j, hj, hr, c, hc, ih (by omega) h⟩

/-- Without a chain of K+1 launches a route in the window has at most K
launches and ends within K sites. -/
lemma route_short {K : ℕ} (hK : ¬ chain m q (K+1) i (Ioc q r)) (hw : w ⊆ Ioc q r)
    (h : Route m (Cell.marks full) q i w cs x p) :
    cs.length ≤ K ∧ |x - i| ≤ (K : ℤ) := by
  have hl : cs.length ≤ K := by
    by_contra hc
    exact hK (chain_mono (chain_shorter (by omega) (route_chain h)) hw)
  refine ⟨hl, (Cell.cell_size h).1.trans ?_⟩
  exact_mod_cast hl

/-- For each site and window some route ends at the same site. -/
lemma wait_route (hn : good n) (i : ℤ) (hw : w ⊆ Ioc q r) :
    ∃ cs p, Route n (Cell.marks full) q i w cs i p := by
  obtain ⟨y, hy⟩ := answer_exists raise hn (Cell.marks full) 0 (fun v hv => hw hv) i
  obtain ⟨cs, p, h, _⟩ := Cell.self_route hy
  exact ⟨cs, p, h⟩

/-- Replay the same moves up to the first site in S and then wait.
The common moves contribute identical rewards on the two records. -/
lemma replay (hn : good n) (hL : 0 ≤ L)
    (out : ∀ j ∉ S, ∀ v ∈ Ioc q r, ring m j v ↔ ring n j v)
    (cap : ∀ j ∈ S, ∀ w ⊆ Ioc q r, ∀ cs x p, Route m (Cell.marks full) q j w cs x p →
      reward (3/4) cs + φ x ≤ φ j + L)
    (h : Route m (Cell.marks full) q i w cs x p) (hw : w ⊆ Ioc q r) :
    ∃ cs' x' p', Route n (Cell.marks full) q i w cs' x' p' ∧
      reward (3/4) cs + φ x ≤ reward (3/4) cs' + φ x' + L := by
  have onS {i x p : ℤ} {w : Set Time} {cs : List ℤ} (hi : i ∈ S) (hw : w ⊆ Ioc q r)
      (h : Route m (Cell.marks full) q i w cs x p) :
      ∃ cs' x' p', Route n (Cell.marks full) q i w cs' x' p' ∧
        reward (3/4) cs + φ x ≤ reward (3/4) cs' + φ x' + L := by
    obtain ⟨cs', p', h'⟩ := wait_route hn i hw
    refine ⟨cs', i, p', h', (cap i hi w hw cs x p h).trans ?_⟩
    linarith only [reward_nonneg cs']
  induction h with
  | @stop i w none =>
    by_cases hi : i ∈ S
    · exact onS hi hw (.stop none)
    · refine ⟨[], i, 0, .stop fun u hu hc => none u hu ?_, by linarith only [hL]⟩
      exact cover_ring.mpr ((out i hi u (hw hu)).mpr (cover_ring.mp hc))
  | @step i w u a g c rest y z hu fire hit last read tail ih =>
    by_cases hi : i ∈ S
    · exact onS hi hw (.step hu fire hit last read tail)
    · have ha : a = i := by
        have hg : g = Cell.cell true := fire.2.symm
        rw [hg, (Cell.cell_data true).1, Finset.mem_singleton] at hit
        omega
      obtain ⟨cs', x', p', h', e⟩ := ih fun v hv => ⟨hv.1, hv.2.le.trans (hw hu).2⟩
      refine ⟨c :: cs', x', _, .step hu ⟨?_, fire.2⟩ hit (fun v hv hc => last v hv ?_) read h', ?_⟩
      · rw [ha]
        exact (out i hi u (hw hu)).mp (ha ▸ fire.1)
      · exact cover_ring.mpr ((out i hi v (hw hv)).mpr (cover_ring.mp hc))
      · rw [reward_step c rest, reward_step c cs']
        linarith only [e]

/-- One direction of the comparison at the top of the box. -/
lemma continuation_replay (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hqr : q ≤ r) (hL : 0 ≤ L) (start : ∀ j, continuation m q j = continuation n q j)
    (out : ∀ j ∉ S, ∀ v ∈ Ioc q r, ring m j v ↔ ring n j v)
    (cap : ∀ j ∈ S, ∀ w ⊆ Ioc q r, ∀ cs x p, Route m (Cell.marks full) q j w cs x p →
      reward (3/4) cs + continuation n q x ≤ continuation n q j + L) (i : ℤ) :
    continuation m r i ≤ continuation n r i + L := by
  obtain ⟨j, hj⟩ := (continuation_cut hp hs hm hqr i).1
  dsimp only at hj
  have hb : best (3/4) m full q r j i ≠ ⊥ := by
    intro h
    rw [h, WithBot.bot_add] at hj
    exact WithBot.bot_ne_coe hj
  obtain ⟨v, hv, cs, ⟨p, h⟩, e⟩ := optimal hm hqr hb
  obtain ⟨cs', x', p', h', g⟩ := replay (φ := continuation n q) hn hL out cap h Subset.rfl
  have up := (continuation_cut hp hs hn hqr i).2 (mem_range_self x')
  have le := move_le_best hp hn hqr (cs := cs') (v := reward (3/4) cs') ⟨⟨p', h'⟩, rfl⟩
  have low : ((reward (3/4) cs' + continuation n q x' : ℝ) : WithBot ℝ) ≤ continuation n r i := by
    rw [WithBot.coe_add]
    exact (add_le_add_left le _).trans up
  rw [hv, ← WithBot.coe_add, WithBot.coe_inj, start, e] at hj
  linarith only [hj, g, WithBot.coe_le_coe.mp low]

/-- The bound for both signs. Neither record has a chain of K+1 launches from S in
the box, and the scores below the box lie between bot on S and top within K sites. -/
theorem continuation_close (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hqr : q ≤ r) (pre : ∀ u ∈ Ioc 0 q, ∀ j, ring n j u ↔ ring m j u)
    (out : ∀ j ∉ S, ∀ v ∈ Ioc q r, ring n j v ↔ ring m j v) {K : ℕ}
    (dn : ∀ j ∈ S, ¬ chain n q (K+1) j (Ioc q r)) (dm : ∀ j ∈ S, ¬ chain m q (K+1) j (Ioc q r))
    {bot top : ℝ} (hbt : bot ≤ top) (low : ∀ j ∈ S, bot ≤ continuation n q j)
    (high : ∀ j ∈ S, ∀ x : ℤ, |x - j| ≤ (K : ℤ) → continuation n q x ≤ top) (i : ℤ) :
    |continuation m r i - continuation n r i| ≤ top + K - bot := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have zero (n : Counts) (hn : good n) (j : ℤ) : continuation n 0 j = 0 := by
    have h2 := congrFun (continuation_eq_run hs hn 0) j
    have h3 := (((hp (3/4) (by constructor <;> norm_num)).2 n hn full).1.1 0 0).1.1 0 le_rfl
    rw [h2]
    exact congrFun h3 j
  have start (j : ℤ) : continuation m q j = continuation n q j := by
    have h := SamePrefix.continuation_abs (n := n) (m := m) (r := 0) (s := q) (t := q)
      (d := 0) pre hp hs hn hm (fun j => by rw [zero n hn, zero m hm]; simp) bot_le le_rfl j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have cap {k : Counts} (dk : ∀ j ∈ S, ¬ chain k q (K+1) j (Ioc q r)) :
      ∀ j ∈ S, ∀ w ⊆ Ioc q r, ∀ cs x p, Route k (Cell.marks full) q j w cs x p →
        reward (3/4) cs + continuation n q x ≤ continuation n q j + (top + K - bot) := by
    intro j hj w hw cs x p h
    obtain ⟨h1, h2⟩ := route_short (dk j hj) hw h
    have h3 : reward (3/4) cs ≤ K :=
      (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).2.trans (Nat.cast_le.mpr h1)
    linarith only [h3, low j hj, high j hj x h2]
  have hL : 0 ≤ top + K - bot := by linarith only [hK, hbt]
  have a := continuation_replay hp hs hn hm hqr hL start
    (fun j hj v hv => (out j hj v hv).symm) (cap dm) i
  have b := continuation_replay hp hs hm hn hqr hL (fun j => (start j).symm) out
    (fun j hj w hw cs x p h => by simpa only [start] using cap dn j hj w hw cs x p h) i
  exact abs_le.mpr ⟨by linarith only [b], by linarith only [a]⟩

end TetrominoDeposition.Sh.Upright.Replay
