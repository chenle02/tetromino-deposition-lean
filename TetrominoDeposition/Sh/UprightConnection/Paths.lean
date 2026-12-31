/- Le Chen. I5, Chapter 20. Adapted from Sh/Tests/ConnectionPaths. The number of steps
bounds motion. Their weighted reward controls the score after extending the two ends.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.LocalWord
public import TetrominoDeposition.Sh.UprightPathsProof
public import TetrominoDeposition.Sh.UprightPathsProofWindow
public import TetrominoDeposition.Sh.Tests.ConnectionPaths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest.Link

open Graphical Shells CuttingPlanarity
open Anchor (pre Span span_pre)
open scoped Classical

variable {n : Counts} {a b c : Layer} {p q : History} {s t : Time} {x y : ℤ}

lemma concatenate (hp : path n a b p) (hq : path n b c q) (he : p.finish = q.start) :
    path n a c (p.join q) ∧ (p.join q).finish = q.finish ∧
      pay (p.join q) = pay p + pay q := by
  obtain ⟨hj,hf,_⟩ := AnchorTest.concatenate hp hq he
  exact ⟨hj,hf,PathProof.pay_join _ _⟩

/-- Every decision pays at least 3/4, so an ordinary path has a nonnegative reward. -/
lemma pay_nn (hn : good n) (hab : Span a b) (hp : path n a b p) : 0 ≤ pay p := by
  have h := ((uprightPaths.{0}.geometry.2 n hn).2 a b hab).2.2 p hp
  have hl : (0 : ℝ) ≤ p.steps.length := Nat.cast_nonneg _
  linarith [h.2.1]

lemma pad {J : Set ℤ} (hn : good n) (hab : Span a b) (hp : path n a b p)
    (hv : p.Confined none J) {A B : Layer} (h : Span A B)
    (hl : A ≤ a) (hr : b ≤ B) :
    ∃ q, path n A B q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.Confined none J ∧ pay p ≤ pay q := by
  obtain ⟨l,h₁,hs,hl'⟩ := AnchorTest.Connection.stay_on hn
    (show Span A a from ⟨h.1,hab.1,hl,hab.2.2.1.trans hab.2.2.2⟩) p.start
  obtain ⟨r,h₂,ht,hr'⟩ := AnchorTest.Connection.stay_on hn
    (show Span b B from ⟨hab.2.1,h.2.1,hr,h.2.2.2⟩) p.finish
  have v₁ : l.Confined none J := by
    intro d _
    rw [hl' d,← site_initial hp.1]
    exact hv _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  have v₂ : r.Confined none J := by
    intro d _
    rw [hr' d]
    exact hv _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  obtain ⟨hp',he,hu⟩ := concatenate h₁ hp (hl' _)
  obtain ⟨hq,hf,hv'⟩ := concatenate hp' h₂ (he.trans ht.symm)
  refine ⟨_,hq,hs,hf.trans (hr' _),AnchorTest.confined_join hp' h₂ (he.trans ht.symm)
    (AnchorTest.confined_join h₁ hp (hl' _) v₁ hv) v₂,?_⟩
  rw [hv',hu]
  linarith only [pay_nn hn ⟨h.1,hab.1,hl,hab.2.2.1.trans hab.2.2.2⟩ h₁,
    pay_nn hn ⟨hab.2.1,h.2.1,hr,h.2.2.2⟩ h₂]

/-- Here the unit-reward expression in the square geometry counts steps. -/
lemma motion (hn : regular n) (hab : Span a b) (hp : path n a b p) (c : Layer) :
    |(p.site c : ℝ) - p.start| ≤ p.steps.length :=
  AnchorTest.Connection.motion hn hab hp c

/-- On a shallow search each step contributes at most one to the bar score. -/
lemma short_history {k : ℕ} (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p)
    (hy : p.start = y) (hd : ¬chain n s k y (Ioc s t)) :
    (p.steps.length : ℝ) ≤ k ∧ pay p ≤ k := by
  have hl : (p.steps.length : ℝ) ≤ k := AnchorTest.Connection.short_history hn hst hp hy hd
  have h := ((uprightPaths.{0}.geometry.2 n hn).2 _ _ (span_pre hst)).2.2 p hp
  exact ⟨hl,h.2.2.1.trans hl⟩

def earns (n : Counts) (s t : Time) (x y : ℤ) (u : ℝ) :=
  ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧ u ≤ pay p

lemma reaches {u : ℝ} (hn : good n) (hst : s ≤ t) (h : u ≤ pairValue (3/4) n ⟨(s,t),hst⟩ x y)
    (h0 : -1 < u) : earns n s t x y u := by
  change u ≤ (best (3/4) n full s t x y).unbotD (-1) at h
  cases he : best (3/4) n full s t x y with
  | bot =>
    rw [he,WithBot.unbotD_bot] at h
    exact (h0.not_ge h).elim
  | coe v =>
    rw [he,WithBot.unbotD_coe] at h
    obtain ⟨_,hm⟩ := ((best_coe hn hst).mp he).1
    obtain ⟨p,hp,hi,hj,_,hv⟩ := (PathProof.moves_iff hn hst).mp hm
    exact ⟨p,hp,hi,hj,h.trans_eq hv.symm⟩

end TetrominoDeposition.Sh.Upright.BarTest.Link
