/-
Le Chen. An extreme winner for each side under attainment and finite winners. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Improve

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {right : Bool} {initial other : ℤ → ℝ → Prop} {terminal : ℤ → WithBot ℝ}

lemma improve_winner (hX : RegularAxis X)
    (hp : Winner (fun r => r.Across X none a b) (SplitPrice initial terminal) p)
    (hq : Winner (fun r => r.Across X none a b) (SplitPrice initial terminal) q)
    (hc : a ≤ c) (h : if right then p.site c < q.site c else q.site c < p.site c) :
    ∃ w, Winner (fun r => r.Across X none a b) (SplitPrice initial terminal) w ∧
      Prefer right a b p w := by
  have h₁ := winner_mem hp
  have h₂ := winner_mem hq
  by_cases hs : if right then p.start < q.start else q.start < p.start
  · exact ⟨q,hq,prefer_start h₁ h₂ hs⟩
  cases right
  · simp only [Bool.false_eq_true,ite_false,not_lt] at h hs
    obtain ⟨t,ht,ha,hb,hm,lt⟩ := first_reversal hX h₁ h₂ hs hc h
    exact ⟨_,exchange_winner (cutting X) hp hq hm,prefer_switch h₁ h₂ ht ha hb hm lt⟩
  · simp only [ite_true,not_lt] at h hs
    obtain ⟨t,ht,ha,hb,hm,lt⟩ := first_reversal hX h₂ h₁ hs hc h
    exact ⟨_,exchange_winner (cutting X) hp hq (meet_symm hm),
      prefer_switch h₁ h₂ ht ha hb (meet_symm hm) lt⟩

/-- Maximality for strict first improvements gives the pointwise envelope
on all layers, without discretizing the whole time axis. -/
lemma extreme_exists (hX : RegularAxis X)
    (ha : Attained (fun r => r.Across X none a b) (SplitPrice initial terminal))
    (hf : {p | Winner (fun r => r.Across X none a b) (SplitPrice initial terminal) p}.Finite) :
    ∃ p, Extreme (fun r => r.Across X none a b) right initial terminal p := by
  obtain ⟨p,hp,hmax⟩ := exists_preferred right a b hf (winner_exists ha)
  refine ⟨p,hp,?_⟩
  intro q hq c hc
  by_contra h
  have he : if right then p.site c < q.site c else q.site c < p.site c := by
    cases right <;> simpa using h
  have h₁ : p.Across X none a b := winner_mem hp
  obtain ⟨w,hw,lt⟩ := improve_winner hX hp hq (h₁.2.1.symm.trans_le hc.2.1) he
  exact hmax w hw lt

end TetrominoDeposition.Shells.CuttingPlanarity
