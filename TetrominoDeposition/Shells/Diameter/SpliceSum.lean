/-
Le Chen. Cost additivity and telescoping on a sequence of cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpliceCut
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p : History} {a b c : Layer}

lemma splice_cost_split (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    (p.restrict a c).cost v = (p.restrict a b).cost v + (p.restrict b c).cost v := by
  have hq := (splice_restrict h hp ha hc hw).1.1
  have he := splice_reward_cut h hq (show (p.restrict a c).On none b from ⟨hb,hab,hbc⟩)
  change (p.restrict a c).reward =
    ((p.restrict a c).restrict a b).reward + ((p.restrict a c).restrict b c).reward at he
  rw [splice_nested_reward p le_rfl hbc,splice_nested_reward p hab le_rfl] at he
  simp only [History.cost,he,Int.cast_add]
  dsimp only [History.duration,History.restrict]
  ring

lemma splice_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : (p.restrict a a).cost v = 0 := by
  have he := splice_cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

lemma splice_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {m : ℕ}
    (hw : p.Within (f 0) (f m)) (v : ℝ) :
    (∑ j ∈ Finset.range m, (p.restrict (f j) (f (j+1))).cost v) =
      (p.restrict (f 0) (f m)).cost v := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero,splice_cost_zero h hp ⟨hl _,hw.1,hw.2.2⟩]
  | succ m ih =>
    have hm := hf (Nat.zero_le m)
    have hs := hf (Nat.le_succ m)
    rw [Finset.sum_range_succ,ih ⟨hw.1,hm,hs.trans hw.2.2⟩,
      splice_cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]

end TetrominoDeposition.Shells.Diameter
