/-
Le Chen. Endpoint and reward identities at ordinary cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma splice_start (h : Cutting X) (hp : p.Valid X none) :
    p.start = p.site p.first := by
  have hr := h.2.1 p none hp p.first ⟨hp.1,le_rfl,hp.2.2.1⟩
  exact congrArg History.start hr.symm

lemma splice_restrict (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    (p.restrict a b).Across X none a b ∧
      (p.restrict a b).start = p.site a ∧ (p.restrict a b).finish = p.site b := by
  obtain ⟨hr,he⟩ := h.1 p none hp a b ha hb hw
  exact ⟨hr,rfl,he b ⟨hw.2.1,le_rfl⟩⟩

lemma splice_join_reward (p q : History) : (p.join q).reward = p.reward + q.reward := by
  simp [History.reward,History.join]

lemma splice_reward_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    p.reward = (p.restrict p.first a).reward + (p.restrict a p.last).reward := by
  rw [← splice_join_reward,h.2.1 p none hp a ha]

lemma splice_nested_reward (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    ((p.restrict a b).restrict c d).reward = (p.restrict c d).reward := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [History.reward,he]

lemma splice_reward (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    p.reward = (p.restrict p.first a).reward + (p.restrict a b).reward +
      (p.restrict b p.last).reward := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := splice_reward_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change (p.restrict p.first b).reward =
    ((p.restrict p.first b).restrict p.first a).reward +
    ((p.restrict p.first b).restrict a b).reward at he
  rw [splice_nested_reward p le_rfl hab,splice_nested_reward p hl le_rfl] at he
  rw [splice_reward_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma splice_cost (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) (speed : ℝ) :
    p.cost speed = (p.restrict p.first a).cost speed + (p.restrict a b).cost speed +
      (p.restrict b p.last).cost speed := by
  simp only [History.cost,History.duration,splice_reward h hp ha hb hw,Int.cast_add]
  dsimp only [History.restrict]
  ring

end TetrominoDeposition.Shells.Diameter
