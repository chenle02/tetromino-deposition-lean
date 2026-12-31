/-
Le Chen. Paths in two clock fields that meet, and see the same clocks between the meeting
and the window, exchange the portions there. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchCompare
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X Y : AxisZ} {p q : History} {a b d : Layer}

/-- The two fields agree at the sites of p between the layers a and b. -/
def SeesSame (X Y : AxisZ) (p : History) (a b : Layer) : Prop :=
  ∀ t, a ≤ before t → after t ≤ b → ∀ e,
    Launch X t (p.site (before t),e) ↔ Launch Y t (p.site (before t),e)

lemma SeesSame.symm (h : SeesSame X Y p a b) : SeesSame Y X p a b :=
  fun t ha hb e => (h t ha hb e).symm

/-- A portion of an ordinary path is a path of the other field. -/
lemma portion (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (hab : a ≤ b) (h : SeesSame X Y p a b) :
    Endpoints Y none a b (p.site a) (p.site b) (p.restrict a b) := by
  refine persist_ends (cut_endpoints hc hp ha hb hab) fun t h1 h2 e => ?_
  have h3 : before t ≤ b := (Diameter.splice_before_lt_after t).le.trans h2
  rw [cut_site hc hp ha hb ⟨h1,h3⟩]
  exact h t h1 h2 e

lemma parts_reward (hc : Cutting X) (hp : p.Valid X none) (hd : p.On none d) :
    (p.reward : ℝ) = (p.restrict p.first d).reward + (p.restrict d p.last).reward := by
  have h := cost_split hc hp hd 0
  simp only [History.cost,zero_mul,zero_sub] at h
  linarith

lemma join_reward (p q : History) : ((p.join q).reward : ℝ) = p.reward + q.reward := by
  simp only [History.reward,History.join,List.map_append,List.sum_append,Int.cast_add]

/-- Exchange the portions after the meeting. The first new path is one of X, the second
one of Y, and the total reward is unchanged. -/
theorem trade_after (hX : Cutting X) (hY : Cutting Y) (hp : p.Valid X none)
    (hq : q.Valid Y none) (hl : p.last = q.last) (hm : p.MeetsAt q none d)
    (h1 : SeesSame X Y p d p.last) (h2 : SeesSame X Y q d q.last) :
    ∃ p' q', Endpoints X none p.first p.last (p.site p.first) (q.site q.last) p' ∧
      Endpoints Y none q.first q.last (q.site q.first) (p.site p.last) q' ∧
      (p'.reward : ℝ) + q'.reward = p.reward + q.reward := by
  obtain ⟨mp,mq,ms⟩ := hm
  have a1 := cut_endpoints hX hp (on_first hp) mp mp.2.1
  have a2 := cut_endpoints hY hq (on_first hq) mq mq.2.1
  have b1 := portion hX hp mp (on_last hp) mp.2.2 h1
  have b2 := portion hY hq mq (on_last hq) mq.2.2 h2.symm
  rw [ms] at a1
  rw [← ms] at a2
  refine ⟨(p.restrict p.first d).join (q.restrict d q.last),
    (q.restrict q.first d).join (p.restrict d p.last),?_,?_,?_⟩
  · have h := join_endpoints hX a1 b2
    rw [← hl] at h ⊢
    exact h
  · have h := join_endpoints hY a2 b1
    rw [hl] at h ⊢
    exact h
  · rw [join_reward,join_reward,parts_reward hX hp mp,parts_reward hY hq mq]
    ring

/-- Exchange the portions before the meeting. -/
theorem trade_before (hX : Cutting X) (hY : Cutting Y) (hp : p.Valid X none)
    (hq : q.Valid Y none) (hf : p.first = q.first) (hm : p.MeetsAt q none d)
    (h1 : SeesSame X Y p p.first d) (h2 : SeesSame X Y q q.first d) :
    ∃ p' q', Endpoints X none p.first p.last (q.site q.first) (p.site p.last) p' ∧
      Endpoints Y none q.first q.last (p.site p.first) (q.site q.last) q' ∧
      (p'.reward : ℝ) + q'.reward = p.reward + q.reward := by
  obtain ⟨mp,mq,ms⟩ := hm
  have a1 := portion hX hp (on_first hp) mp mp.2.1 h1
  have a2 := portion hY hq (on_first hq) mq mq.2.1 h2.symm
  have b1 := cut_endpoints hX hp mp (on_last hp) mp.2.2
  have b2 := cut_endpoints hY hq mq (on_last hq) mq.2.2
  rw [ms] at a1
  rw [← ms] at a2
  refine ⟨(q.restrict q.first d).join (p.restrict d p.last),
    (p.restrict p.first d).join (q.restrict d q.last),?_,?_,?_⟩
  · have h := join_endpoints hX a2 b1
    rw [← hf] at h ⊢
    exact h
  · have h := join_endpoints hY a1 b2
    rw [hf] at h ⊢
    exact h
  · rw [join_reward,join_reward,parts_reward hX hp mp,parts_reward hY hq mq]
    ring

end TetrominoDeposition.Exchange.Match
