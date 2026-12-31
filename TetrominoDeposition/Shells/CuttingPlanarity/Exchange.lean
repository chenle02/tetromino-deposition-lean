/-
Le Chen. Exchanging tails preserves both optimal scores. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.WinnerScore
public import TetrominoDeposition.Shells.CuttingPlanarity.Switch
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.CuttingPlanarity

variable {X : Cell.AxisZ} {a b c : Layer} {p q : History}
  {initial other : ℤ → ℝ → Prop} {terminal : ℤ → WithBot ℝ}

/-- The two competitors retain their own offers and trade terminal values.
Their combined score stays fixed. Each separate upper bound is tight. -/
lemma exchange_winner (cut : Cutting X)
    (hp : Winner (fun r => r.Across X none a b) (SplitPrice initial terminal) p)
    (hq : Winner (fun r => r.Across X none a b) (SplitPrice other terminal) q)
    (hm : p.MeetsAt q none c) :
    Winner (fun r => r.Across X none a b) (SplitPrice initial terminal)
      ((p.restrict a c).join (q.restrict c b)) := by
  obtain ⟨s,t,hs,ht,hmax⟩ := winner_offer hp
  obtain ⟨u,v,hu,hv,hmax'⟩ := winner_offer hq
  have h₁ := winner_mem hp
  have h₂ := winner_mem hq
  have hm' : q.MeetsAt p none c := ⟨hm.2.1,hm.1,hm.2.2.symm⟩
  obtain ⟨hw,ew,fw,_⟩ := meet_join cut h₁ h₂ hm
  obtain ⟨hz,ez,fz,_⟩ := meet_join cut h₂ h₁ hm'
  have le₁ := offer_le (s := s) (t := v) hmax hw (by rw [ew]; exact hs) (by rw [fw]; exact hv)
  have le₂ := offer_le (s := u) (t := t) hmax' hz (by rw [ez]; exact hu) (by rw [fz]; exact ht)
  refine ⟨_,s + v + ((p.restrict a c).join (q.restrict c b)).reward,hmax,
    ⟨hw,s+v,⟨s,v,by rw [ew]; exact hs,by rw [fw]; exact hv,rfl⟩,rfl⟩,?_⟩
  rw [switched_reward,reward_parts cut h₁ hm.1,Int.cast_add,Int.cast_add] at le₁ ⊢
  rw [switched_reward,reward_parts cut h₂ hm.2.1,Int.cast_add,Int.cast_add] at le₂
  linarith only [le₁,le₂]

end TetrominoDeposition.Shells.CuttingPlanarity
