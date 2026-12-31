/-
Le Chen. P:sh-chord B2. Blocks and levels read backwards from the output. Adapted from
Cell/Edge/JoinChain. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Records

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace

/-! ### Blocks of windows -/

/-- Each level specifies the physical interval length and the two choices of
displacement and ordinary weight. True selects the faster rule. -/
structure Kit where
  l : Time
  ch : Bool → Film → ℤ
  wt : Bool → Film → ℤ

namespace Kit

variable (k : Kit) (v0 : ℝ)

/-- The positive shortfall of a choice from l v0. -/
def sf (b : Bool) (w : Film) : ℝ := max ((k.l : ℝ) * v0 - k.wt b w) 0

/-- The window films on which the choice is a lower bound for the passage. -/
def goodSet (b : Bool) : Set Film :=
  {w | probe (initialWindow k.l) (k.ch b w) 0 (k.wt b w) (tape w)}

lemma sf_nonneg (b : Bool) (w : Film) : 0 ≤ k.sf v0 b w := le_max_right _ _

/-- A block of n windows over [a, a + n l], built backwards from the output site y.
Record the displacement of its start from y and the sum of the shortfalls. The window at a is
rolled so that the site reached by the later windows becomes 0. -/
def blk (typ : ℕ → Bool) : ℕ → Time → ℤ → Film → ℤ × ℝ
  | 0, _, _, _ => (0, 0)
  | n + 1, a, y, f =>
    let p := blk typ n (a + k.l) y f
    let w := roll (-(y + p.1)) (excerpt a k.l f)
    (p.1 + k.ch (typ n) w, p.2 + k.sf v0 (typ n) w)

/-- Every window of the block is good. -/
def blkGood (typ : ℕ → Bool) : ℕ → Time → ℤ → Film → Prop
  | 0, _, _, _ => True
  | n + 1, a, y, f =>
    blkGood typ n (a + k.l) y f ∧
      roll (-(y + (k.blk v0 typ n (a + k.l) y f).1)) (excerpt a k.l f) ∈ k.goodSet (typ n)

end Kit

/-! ### Chains of levels -/

/-- A plan gives the kits, numbers of windows, number of fast choices as a
function of the remaining displacement, input site and physical speed. -/
structure Plan where
  kit : ℕ → Kit
  nn : ℕ → ℕ
  cnt : ℕ → ℤ → ℕ
  x : ℤ
  v0 : ℝ

namespace Plan

variable (P : Plan)

/-- The duration of level i. -/
def dur (i : ℕ) : Time := P.nn i • (P.kit i).l

/-- The total duration of levels 0, …, k − 1. -/
def tot (k : ℕ) : Time := ∑ i ∈ Finset.range k, P.dur i

/-- The first `cnt` windows from the output use the fast choice. -/
def typ (i : ℕ) (d : ℤ) : ℕ → Bool := fun j => decide (j < P.cnt i d)

/-- The chain of levels 0, …, k − 1 over [a, a + tot k], level 0 last in time, built
backwards from the output 0. Record the start site and the sum of shortfalls. -/
def pc : ℕ → Time → Film → ℤ × ℝ
  | 0, _, _ => (0, 0)
  | k + 1, a, f =>
    let p := pc k (a + P.dur k) f
    let q := (P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f
    (p.1 + q.1, p.2 + q.2)

def pcGood : ℕ → Time → Film → Prop
  | 0, _, _ => True
  | k + 1, a, f =>
    pcGood k (a + P.dur k) f ∧
      (P.kit k).blkGood P.v0 (P.typ k (P.x - (P.pc k (a + P.dur k) f).1)) (P.nn k) a
        (P.pc k (a + P.dur k) f).1 f

lemma tot_succ (k : ℕ) : P.tot (k + 1) = P.dur k + P.tot k := by
  rw [tot, Finset.sum_range_succ, add_comm]; rfl

end Plan

/-! ### Realizing the chain by a path -/

section Path

variable {f : Film}

lemma window_path (hf : readyFilm f) {k : Kit} {b : Bool} {a : Time} {z : ℤ}
    (hw : roll (-z) (excerpt a k.l f) ∈ k.goodSet b) :
    ((k.wt b (roll (-z) (excerpt a k.l f)) : ℤ) : WithBot ℤ) ≤
      passage (frames f) f.val.2 a (a + k.l) (z + k.ch b (roll (-z) (excerpt a k.l f))) z := by
  set w := roll (-z) (excerpt a k.l f)
  have h1 : probe (initialWindow k.l) (k.ch b w) 0 (k.wt b w) (tape w) := hw
  have h2 := (shift_probe hf a k.l (-z) (z + k.ch b w) z (k.wt b w)).mp (by
    have e1 : z + k.ch b w + -z = k.ch b w := by ring
    have e2 : z + -z = 0 := by ring
    rw [e1, e2]; exact h1)
  exact (probe_excerpt hf a k.l _ _ _).mp h2

theorem blk_path (hf : readyFilm f) (k : Kit) (v0 : ℝ) (typ : ℕ → Bool) (n : ℕ) :
    ∀ (a : Time) (y : ℤ), k.blkGood v0 typ n a y f →
      ∃ q : ℤ, (q : WithBot ℤ) ≤
          passage (frames f) f.val.2 a (a + n • k.l) (y + (k.blk v0 typ n a y f).1) y ∧
        (n : ℝ) * k.l * v0 - (k.blk v0 typ n a y f).2 ≤ q := by
  induction n with
  | zero =>
    intro a y _
    refine ⟨0, ?_, by simp [Kit.blk]⟩
    simpa [Kit.blk] using passage_stay (b := f.val.2) (y := y) hf.1 (le_refl a)
  | succ n ih =>
    intro a y hg
    obtain ⟨hg1, hg2⟩ := hg
    obtain ⟨q, hq, hqv⟩ := ih (a + k.l) y hg1
    set p := k.blk v0 typ n (a + k.l) y f with hp
    set w := roll (-(y + p.1)) (excerpt a k.l f) with hw
    have hwin := window_path hf hg2
    refine ⟨k.wt (typ n) w + q, ?_, ?_⟩
    · have hj := join_bound (b := f.val.2) (x := y + p.1 + k.ch (typ n) w) (z := y + p.1)
        (y := y) hf.1 (le_self_add : a ≤ a + k.l)
        (show a + k.l ≤ a + (n + 1) • k.l by rw [succ_nsmul', ← add_assoc]; exact le_self_add)
      have ht : a + k.l + n • k.l = a + (n + 1) • k.l := by rw [succ_nsmul', add_assoc]
      rw [ht] at hq
      have hb : (k.blk v0 typ (n + 1) a y f).1 = p.1 + k.ch (typ n) w := rfl
      rw [hb, ← add_assoc, WithBot.coe_add]
      exact le_trans (add_le_add hwin hq) hj
    · have hb : (k.blk v0 typ (n + 1) a y f).2 = p.2 + k.sf v0 (typ n) w := rfl
      rw [hb]
      have hs : (k.l : ℝ) * v0 - k.wt (typ n) w ≤ k.sf v0 (typ n) w := le_max_left _ _
      push_cast
      linarith

theorem pc_path (hf : readyFilm f) (P : Plan) (k : ℕ) :
    ∀ a : Time, P.pcGood k a f →
      ∃ q : ℤ, (q : WithBot ℤ) ≤ passage (frames f) f.val.2 a (a + P.tot k) (P.pc k a f).1 0 ∧
        (P.tot k : ℝ) * P.v0 - (P.pc k a f).2 ≤ q := by
  induction k with
  | zero =>
    intro a _
    refine ⟨0, ?_, by simp [Plan.pc, Plan.tot]⟩
    simpa [Plan.pc, Plan.tot] using passage_stay (b := f.val.2) (y := 0) hf.1 (le_refl a)
  | succ k ih =>
    intro a hg
    obtain ⟨hg1, hg2⟩ := hg
    obtain ⟨q, hq, hqv⟩ := ih (a + P.dur k) hg1
    set p := P.pc k (a + P.dur k) f with hp
    obtain ⟨q', hq', hqv'⟩ := blk_path hf (P.kit k) P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 hg2
    refine ⟨q' + q, ?_, ?_⟩
    · have hj := join_bound (b := f.val.2)
        (x := p.1 + ((P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f).1)
        (z := p.1) (y := 0) hf.1 (le_self_add : a ≤ a + P.dur k)
        (show a + P.dur k ≤ a + P.tot (k + 1) by rw [P.tot_succ, ← add_assoc]; exact le_self_add)
      have ht : a + P.dur k + P.tot k = a + P.tot (k + 1) := by rw [P.tot_succ, add_assoc]
      rw [ht] at hq
      rw [WithBot.coe_add]
      exact le_trans (add_le_add hq' hq) hj
    · have h1 : (P.pc (k + 1) a f).2 =
          p.2 + ((P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f).2 := rfl
      have h2 : ((P.tot (k + 1) : Time) : ℝ) = (P.nn k : ℝ) * (P.kit k).l + P.tot k := by
        rw [P.tot_succ, NNReal.coe_add, Plan.dur, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      rw [h1, h2]
      push_cast
      nlinarith

end Path

end TetrominoDeposition.Sh.ChordEdge.Joining
