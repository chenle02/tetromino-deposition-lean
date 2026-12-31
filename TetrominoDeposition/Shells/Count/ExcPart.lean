/-
Le Chen. Duration, score and step count for cuts in the changed band. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcDecompose
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X : AxisZ} {u b : ℝ} {p q : History} {a : Layer}

def Portion (X : AxisZ) (u b : ℝ) (p : History) : Prop :=
  p.Valid X none ∧ before u ≤ p.first ∧ p.last ≤ after (u+b)

lemma Portion.left (hp : Portion X u b p) (h : Cutting X) (ha : p.On none a) :
    Portion X u b (p.restrict p.first a) ∧ (p.restrict p.first a).start = p.start ∧
      (p.restrict p.first a).finish = p.site a := by
  obtain ⟨hq,_,hf⟩ := splice_restrict h hp.1 hp.1.1 ha.1 ⟨le_rfl,ha.2⟩
  exact ⟨⟨hq.1,hp.2.1,ha.2.2.trans hp.2.2⟩,(splice_start h hp.1).symm,hf⟩

lemma Portion.right (hp : Portion X u b p) (h : Cutting X) (ha : p.On none a) :
    Portion X u b (p.restrict a p.last) ∧ (p.restrict a p.last).start = p.site a ∧
      (p.restrict a p.last).finish = p.finish := by
  obtain ⟨hq,hi,hf⟩ := splice_restrict h hp.1 ha.1 hp.1.2.1 ⟨ha.2.1,ha.2.2,le_rfl⟩
  exact ⟨⟨hq.1,hp.2.1.trans ha.2.1,hp.2.2⟩,hi,hf⟩

lemma add_join (ha : p.last = q.first) (v : ℝ) :
    (p.join q).centered v = p.centered v + q.centered v := by
  simp only [History.centered,Diameter.splice_join_reward,Int.cast_add]
  dsimp only [History.duration,History.join]
  rw [ha]
  ring

lemma add_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    p.centered v = (p.restrict p.first a).centered v + (p.restrict a p.last).centered v := by
  rw [← add_join rfl,h.2.1 _ _ hp _ ha]

lemma length_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    (p.restrict p.first a).steps.length + (p.restrict a p.last).steps.length =
      p.steps.length := by
  have hh := congrArg (fun x : History => x.steps.length) (h.2.1 _ _ hp _ ha)
  simpa only [History.join,List.length_append] using hh

lemma length_pos (hne : p.start ≠ p.finish) : 0 < p.steps.length := by
  apply List.length_pos_iff.mpr
  intro he
  apply hne
  simp [History.finish,History.site,History.word,he,Cell.tracedSites]

end Exc

end TetrominoDeposition.Shells.Count
