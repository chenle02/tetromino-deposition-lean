/-
Le Chen. Proof: a path of the film over the window (-T, 0) read as pieces
of paths of the second record, cut at two ages, with the sites that it visits. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.Interior.Setting
public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Shells.Interior.Own
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.Interior.TwinBest
import TetrominoDeposition.Ring.DyadicBox.Closure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Graphical (Time)
open Ages (Diagram)
open Cell (AxisZ tracedSites)
open Shells
open Shells.Diameter
open Shells.Interior (Own)
open Ring.Lift (seen visits seen_cons)
open Ring.Confined (traceLine)

lemma traced_seen (cs : List ℤ) (y : ℤ) (j : ℕ) : tracedSites cs y j ∈ seen y (visits y cs) := by
  induction cs generalizing y j with
  | nil => simp [tracedSites, seen]
  | cons c l ih =>
    rw [visits, seen_cons]
    cases j with
    | zero => exact mem_insert _ _
    | succ k => exact mem_insert_of_mem _ (ih (y + c) k)

/-- The visited sites of a history. -/
def trail (p : History) : Set ℤ := seen p.start (visits p.start p.word)

lemma site_trail (p : History) (c : Layer) : p.site c ∈ trail p := traced_seen _ _ _

section Routes

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {s t : Time} {p : History}

lemma history_line (hn : Graphical.good (X.N w.2)) (hst : s ≤ t)
    (hp : p.Across (film X w) none (before (-(t:ℝ))) (before (-(s:ℝ)))) :
    traceLine (X.N w.2) (X.B w.2) s (Ioc s t) p.start p.finish p.reward (trail p) := by
  have h : (p.word, p.finish, p.reward) ∈
      Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) s t p.start := by
    rw [← (passageAgreement (X.N w.2) hn (X.B w.2) (Cell.stored X.N X.B w.1) s t hst p.start).1]
    exact ⟨p, hp, rfl, rfl⟩
  exact ⟨p.word, h, rfl⟩

lemma line_history (hn : Graphical.good (X.N w.2)) (hst : s ≤ t) {x y q : ℤ} {V : Set ℤ}
    (h : traceLine (X.N w.2) (X.B w.2) s (Ioc s t) x y q V) :
    ∃ p : History, p.Across (film X w) none (before (-(t:ℝ))) (before (-(s:ℝ))) ∧
      p.start = x ∧ p.finish = y ∧ p.reward = q := by
  obtain ⟨cs, h, -⟩ := h
  have h' : (cs, y, q) ∈ Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) s t x := h
  rw [← (passageAgreement (X.N w.2) hn (X.B w.2) (Cell.stored X.N X.B w.1) s t hst x).1] at h'
  obtain ⟨p, hp, hx, he⟩ := h'
  simp only [Prod.mk.injEq] at he
  exact ⟨p, hp, hx, he.2.1.symm, he.2.2.symm⟩

lemma piece_line (hn : Graphical.good (X.N w.2)) {r : ℝ} {b : Time} {x y q : ℤ} {V : Set ℤ} :
    pieceOn X r (Ioc (X.physical r) b) x y q V w.2 ↔
      traceLine (X.N w.2) (X.B w.2) (X.physical r) (Ioc (X.physical r) b) x y q V :=
  (Ring.dyadicBox (X.N w.2) (X.B w.2) hn.1).1 _ _ _ _ _ _

end Routes

section Cuts

variable {Y : AxisZ} {p : History} {a b : Layer} {s : ℝ}

/-- A quiet cut adds no reward. -/
lemma quiet_reward (hc : Cutting Y) (hp : p.Valid Y none) (ha : IsLayer none a)
    (hl : p.first ≤ a) (hs : a ≤ before s) (hr : after s ≤ p.last) (hq : ∀ z, ¬ Launch Y s z) :
    (p.restrict a (after s)).reward = (p.restrict a (before s)).reward := by
  have hlt := (splice_before_lt_after s).le
  have h1 := (splice_restrict hc hp ha (.inr (.inl rfl)) ⟨hl, hs.trans hlt, hr⟩).1
  have h2 := splice_reward_cut hc h1.1 (a := before s) ⟨.inl rfl, hs, hlt⟩
  change (p.restrict a (after s)).reward = ((p.restrict a (after s)).restrict a (before s)).reward +
    ((p.restrict a (after s)).restrict (before s) (after s)).reward at h2
  have h3 := (splice_restrict hc hp (.inl rfl) (.inr (.inl rfl)) ⟨hl.trans hs, hlt, hr⟩).1
  rw [splice_nested_reward p le_rfl hlt, splice_nested_reward p hs le_rfl,
    (splice_quiet hq h3).2, add_zero] at h2
  exact h2

/-- The site does not change at a quiet cut. -/
lemma quiet_site (hc : Cutting Y) (hp : p.Valid Y none) (hl : p.first ≤ before s)
    (hr : after s ≤ p.last) (hq : ∀ z, ¬ Launch Y s z) : p.site (after s) = p.site (before s) := by
  have h := splice_restrict hc hp (.inl rfl) (.inr (.inl rfl))
    ⟨hl, (splice_before_lt_after s).le, hr⟩
  rw [← h.2.1, ← h.2.2]
  exact (splice_quiet hq h.1).1

lemma layer_between {c : Layer} (hc : IsLayer none c) (h : c ≤ after s) :
    c ≤ before s ∨ c = after s := by
  have ht : time c ≤ s := Prod.Lex.monotone_fst _ _ h
  rcases ht.lt_or_eq with h1 | h1
  · exact .inl (Prod.Lex.le_iff.2 (.inl h1))
  · rcases hc with e | e | e
    · left; rw [e, h1]
    · right; rw [e, h1]
    · exact absurd rfl e.1

/-- The sites up to a quiet cut are visited by the piece that ends before the cut. -/
lemma site_piece (hc : Cutting Y) (hp : p.Valid Y none) (ha : IsLayer none a)
    (hl : p.first ≤ a) (hs : a ≤ before s) (hr : after s ≤ p.last) (hq : ∀ z, ¬ Launch Y s z)
    {c : Layer} (hc' : IsLayer none c) (h1 : a ≤ c) (h2 : c ≤ after s) :
    p.site c ∈ trail (p.restrict a (before s)) := by
  have hlt := (splice_before_lt_after s).le
  have key : ∀ c, a ≤ c → c ≤ before s → p.site c ∈ trail (p.restrict a (before s)) := by
    intro c h1 h2
    rw [← (hc.1 p none hp a (before s) ha (.inl rfl) ⟨hl, hs, hlt.trans hr⟩).2 c ⟨h1, h2⟩]
    exact site_trail _ _
  rcases layer_between hc' h2 with h | rfl
  · exact key c h1 h
  · rw [quiet_site hc hp (hl.trans hs) hr hq]
    exact key _ hs le_rfl

end Cuts

section Film

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {p : History}

lemma physical_real (X : Diagram S) {t : ℝ} (ht : 0 ≤ t) : (X.physical t : ℝ) = t / X.α :=
  Real.coe_toNNReal _ (div_nonneg ht X.pos.le)

lemma physical_zero (X : Diagram S) : X.physical 0 = 0 := by simp [Diagram.physical]

lemma physical_lt (X : Diagram S) {r f : ℝ} (hr : 0 ≤ r) (h : r < f) :
    X.physical r < X.physical f := by
  rw [← NNReal.coe_lt_coe, physical_real X hr, physical_real X (hr.trans h.le)]
  exact div_lt_div_of_pos_right h X.pos

/-- **The dictionary.** A path of the film over the last t units of age, cut at the ages r < f. -/
theorem slab_pieces (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2)) {t r f : ℝ}
    (hr : 0 ≤ r) (hrf : r < f) (hf : f ≤ t)
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z)
    (hp : slab (-(t / X.α)) (t / X.α) (film X w) p) :
    let m := Ioc (X.physical r) (X.physical f)
    let W := Ioc 0 (X.physical t)
    let P := p.restrict (before (-(f / X.α))) (after (-(r / X.α)))
    ∃ (i j q₁ q₃ : ℤ) (V₁ V₂ V₃ : Set ℤ),
      pieceOn X f ((W ∩ Ici (X.physical f)) \ m) p.start i q₁ V₁ w.2 ∧
      pieceOn X r m i j P.reward V₂ w.2 ∧
      pieceOn X 0 ((W ∩ Iic (X.physical r)) \ m) j p.finish q₃ V₃ w.2 ∧
      p.reward = q₁ + P.reward + q₃ ∧
      ∀ c, IsLayer none c → before (-(f / X.α)) ≤ c → c ≤ after (-(r / X.α)) → p.site c ∈ V₂ := by
  intro m W P
  have hα : (0:ℝ) < X.α := X.pos
  have hf0 : 0 ≤ f := hr.trans hrf.le
  have ht0 : 0 ≤ t := hf0.trans hf
  have hlast : p.last = after 0 := by rw [hp.2.2, neg_add_cancel]
  have hfirst : p.first = before (-(t / X.α)) := hp.2.1
  have b1 : before (-(t / X.α)) ≤ before (-(f / X.α)) := by
    refine Prod.Lex.toLex_mono ⟨?_, le_rfl⟩
    exact neg_le_neg (div_le_div_of_nonneg_right hf hα.le)
  have b2 : before (-(f / X.α)) ≤ before (-(r / X.α)) := by
    refine Prod.Lex.toLex_mono ⟨?_, le_rfl⟩
    exact neg_le_neg (div_le_div_of_nonneg_right hrf.le hα.le)
  have b3 : before (-(r / X.α)) ≤ before 0 := by
    refine Prod.Lex.toLex_mono ⟨?_, le_rfl⟩
    exact neg_nonpos.2 (div_nonneg hr hα.le)
  have b4 : after (-(r / X.α)) ≤ after 0 := by
    refine Prod.Lex.toLex_mono ⟨?_, le_rfl⟩
    exact neg_nonpos.2 (div_nonneg hr hα.le)
  have b5 := (splice_before_lt_after 0).le
  have b6 := (splice_before_lt_after (-(r / X.α))).le
  have L (x : ℝ) : IsLayer none (before x) := .inl rfl
  have A1 := splice_restrict hc hp.1 (L _) (L _)
    (show p.Within (before (-(t / X.α))) (before (-(f / X.α))) from
      ⟨hfirst.le, b1, (b2.trans (b3.trans b5)).trans hlast.ge⟩)
  have A2 := splice_restrict hc hp.1 (L _) (L _)
    (show p.Within (before (-(f / X.α))) (before (-(r / X.α))) from
      ⟨hfirst.le.trans b1, b2, (b3.trans b5).trans hlast.ge⟩)
  have A3 := splice_restrict hc hp.1 (L _) (L _)
    (show p.Within (before (-(r / X.α))) (before 0) from
      ⟨hfirst.le.trans (b1.trans b2), b3, b5.trans hlast.ge⟩)
  have s0 : p.start = p.site (before (-(t / X.α))) := by rw [splice_start hc hp.1, hfirst]
  have s1 : p.finish = p.site (before 0) := by
    rw [History.finish, hlast]
    exact quiet_site hc hp.1 (hfirst.le.trans (b1.trans (b2.trans b3))) hlast.ge h0
  have hrew : p.reward = (p.restrict (before (-(t / X.α))) (before (-(f / X.α)))).reward +
      P.reward + (p.restrict (before (-(r / X.α))) (before 0)).reward := by
    rw [splice_reward hc hp.1 (L (-(f / X.α))) (L (-(r / X.α)))
      ⟨hfirst.le.trans b1, b2, (b3.trans b5).trans hlast.ge⟩, hfirst, hlast,
      quiet_reward hc hp.1 (L _) (hfirst.le.trans (b1.trans b2)) b3 hlast.ge h0,
      ← quiet_reward hc hp.1 (L _) (hfirst.le.trans b1) b2 (b4.trans hlast.ge) hq]
  have pr := physical_real X hr
  have pf := physical_real X hf0
  have pt := physical_real X ht0
  have hlt : X.physical r < X.physical f := physical_lt X hr hrf
  have hft : X.physical f ≤ X.physical t := by
    rw [← NNReal.coe_le_coe, pf, pt]
    exact div_le_div_of_nonneg_right hf hα.le
  have e1 : (W ∩ Ici (X.physical f)) \ m = Ioc (X.physical f) (X.physical t) := by
    ext u
    simp only [W, m, mem_sdiff, mem_inter_iff, mem_Ioc, mem_Ici, not_and, not_le]
    exact ⟨fun h => ⟨h.2 (hlt.trans_le h.1.2), h.1.1.2⟩,
      fun h => ⟨⟨⟨zero_le.trans_lt h.1, h.2⟩, h.1.le⟩, fun _ => h.1⟩⟩
  have e3 : (W ∩ Iic (X.physical r)) \ m = Ioc (X.physical 0) (X.physical r) := by
    ext u
    simp only [W, m, mem_sdiff, mem_inter_iff, mem_Ioc, mem_Iic, not_and, not_le, physical_zero]
    exact ⟨fun h => ⟨h.1.1.1, h.1.2⟩,
      fun h => ⟨⟨⟨h.1, h.2.trans (hlt.le.trans hft)⟩, h.2⟩, fun h' => absurd h.2 h'.not_ge⟩⟩
  have T1 := history_line hn hft (by rw [pf, pt]; exact A1.1)
  have T2 := history_line hn hlt.le (by rw [pf, pr]; exact A2.1)
  have T3 := history_line hn (zero_le : (0:Time) ≤ X.physical r)
    (by rw [pr, NNReal.coe_zero, neg_zero]; exact A3.1)
  rw [A1.2.1, A1.2.2, ← s0] at T1
  rw [A2.2.1, A2.2.2, ← quiet_reward hc hp.1 (L _) (hfirst.le.trans b1) b2 (b4.trans hlast.ge) hq]
    at T2
  rw [A3.2.1, A3.2.2, ← s1, ← physical_zero X] at T3
  have U1 := (piece_line hn).2 T1
  have U3 := (piece_line hn).2 T3
  rw [← e1] at U1
  rw [← e3] at U3
  exact ⟨_, _, _, _, _, _, _, U1, (piece_line hn).2 T2, U3, hrew, fun c h1 h2 h3 =>
    site_piece hc hp.1 (L _) (hfirst.le.trans b1) b2 (b4.trans hlast.ge) hq h1 h2 h3⟩

/-- The whole path is a path of the record. -/
theorem slab_line (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2)) {t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) (hp : slab (-(t / X.α)) (t / X.α) (film X w) p) :
    pieceOn X 0 (Ioc 0 (X.physical t)) p.start p.finish p.reward
      (trail (p.restrict (before (-(t / X.α))) (before 0))) w.2 := by
  have hlast : p.last = after 0 := by rw [hp.2.2, neg_add_cancel]
  have hfirst : p.first = before (-(t / X.α)) := hp.2.1
  have b1 : before (-(t / X.α)) ≤ before 0 := by
    refine Prod.Lex.toLex_mono ⟨?_, le_rfl⟩
    exact neg_nonpos.2 (div_nonneg ht X.pos.le)
  have b5 := (splice_before_lt_after 0).le
  have A := splice_restrict hc hp.1 (.inl rfl) (.inl rfl)
    (show p.Within (before (-(t / X.α))) (before 0) from ⟨hfirst.le, b1, b5.trans hlast.ge⟩)
  have T := history_line hn (zero_le : (0:Time) ≤ X.physical t)
    (by rw [physical_real X ht, NNReal.coe_zero, neg_zero]; exact A.1)
  have s0 : p.start = p.site (before (-(t / X.α))) := by rw [splice_start hc hp.1, hfirst]
  have s1 : p.finish = p.site (before 0) := by
    rw [History.finish, hlast]
    exact quiet_site hc hp.1 (hfirst.le.trans b1) hlast.ge h0
  have s2 : p.reward = (p.restrict (before (-(t / X.α))) (before 0)).reward := by
    rw [← quiet_reward hc hp.1 (.inl rfl) hfirst.le b1 hlast.ge h0]
    have h := splice_reward_cut hc hp.1 (a := after 0)
      ⟨.inr (.inl rfl), hfirst.le.trans (b1.trans b5), hlast.ge⟩
    have h2 : (p.restrict (after 0) p.last).reward = 0 := by
      rw [hlast]
      have e : (p.restrict (after 0) (after 0)).steps = [] := by
        simp only [History.restrict, List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
        exact fun d _ h1 h2 => absurd h1 h2.not_gt
      simp [History.reward, e]
    rw [h2, add_zero, hfirst] at h
    exact h
  rw [A.2.1, A.2.2, ← s0, ← s1, ← s2, ← physical_zero X] at T
  have U := (piece_line hn).2 T
  rwa [physical_zero] at U

/-- A path of the record between two sites is a path of the film. -/
theorem piece_slab (hn : Graphical.good (X.N w.2)) {t : ℝ} (ht : 0 < t)
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) {x y q : ℤ} {V : Set ℤ}
    (h : pieceOn X 0 (Ioc 0 (X.physical t)) x y q V w.2) :
    ∃ p : History, slab (-(t / X.α)) (t / X.α) (film X w) p ∧ p.start = x ∧ p.finish = y ∧
      p.reward = q := by
  rw [← physical_zero X] at h
  obtain ⟨p, hp, hx, hy, hq⟩ := line_history hn (by rw [physical_zero]; exact zero_le)
    ((piece_line hn).1 h)
  rw [physical_real X ht.le, physical_zero, NNReal.coe_zero, neg_zero] at hp
  have hp' : panel (-(t / X.α)) (t / X.α) (film X w) p := by
    rw [panel, neg_add_cancel]
    exact hp
  have h0' : ∀ z, ¬ Launch (film X w) (-(t / X.α) + t / X.α) z := by
    rw [neg_add_cancel]
    exact h0
  have h1 := Shells.Interior.shut_panel h0' hp'
  exact ⟨_, h1.1, hx, h1.2.trans hy, hq⟩

/-- What it means to be near the best for the own pair. -/
lemma own_best {Y : AxisZ} {a T y K b : ℝ} (hp : Own a T y K b Y p) : slab a T Y p ∧
    ∀ q : History, slab a T Y q → q.start = p.start → q.finish = p.finish →
      (q.reward:ℝ) ≤ p.reward + b := by
  obtain ⟨-, -, e, ⟨m, s, hm, ⟨hs, u, ⟨_, -, hu⟩, rfl⟩, he⟩, hb⟩ := hp
  refine ⟨hs, fun q hq hx hy => ?_⟩
  rcases hm with ⟨-, h⟩ | ⟨g, hg, h⟩
  · exact absurd h (WithBot.coe_ne_bot)
  obtain rfl : m = g := WithBot.coe_inj.1 h
  have := hg.2 ⟨q, hq, 0, ⟨0, by rw [hx, hy], rfl⟩, rfl⟩
  have hu' : u = 0 := hu.symm
  linarith

end Film

end TetrominoDeposition.Mix.Interior
