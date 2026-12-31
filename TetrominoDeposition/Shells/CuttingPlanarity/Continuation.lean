/-
Le Chen. Extremes with common terminal reward agree after any meeting. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Improve
public import TetrominoDeposition.Shells.CuttingPlanarity.SameTrace

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {right : Bool} {initial other : ℤ → ℝ → Prop} {terminal : ℤ → WithBot ℝ}

lemma extreme_tail
    (hp : Extreme (fun r => r.Across X none a b) right initial terminal p)
    (hq : Winner (fun r => r.Across X none a b) (SplitPrice other terminal) q)
    (hm : p.MeetsAt q none c) {d : Layer} (hd : IsLayer none d) (hw : d ∈ Icc c b) :
    if right then q.site d ≤ p.site d else p.site d ≤ q.site d := by
  have h₁ := winner_mem hp.1
  have h₂ := winner_mem hq
  have hv := exchange_winner (cutting X) hp.1 hq hm
  have ho : p.On none d :=
    ⟨hd,hm.1.2.1.trans hw.1, hw.2.trans_eq h₁.2.2.symm⟩
  have hle := hp.2 _ hv d ho
  have he := (meet_join (cutting X) h₁ h₂ hm).2.2.2.2 d hw
  rw [he] at hle
  exact hle

lemma continuation
    (hp : Extreme (fun r => r.Across X none a b) right initial terminal p)
    (hq : Extreme (fun r => r.Across X none a b) right other terminal q)
    (hm : p.MeetsAt q none c) :
    p.restrict c b = q.restrict c b := by
  have h₁ := winner_mem hp.1
  have h₂ := winner_mem hq.1
  have hb : IsLayer none b := h₁.2.2 ▸ h₁.1.2.1
  have hle := hm.1.2.2.trans_eq h₁.2.2
  obtain ⟨u,eu⟩ := (cutting X).1 p none h₁.1 c b hm.1.1 hb
    ⟨hm.1.2.1,hle,h₁.2.2.symm.le⟩
  obtain ⟨v,ev⟩ := (cutting X).1 q none h₂.1 c b hm.1.1 hb
    ⟨hm.2.1.2.1,hle,h₂.2.2.symm.le⟩
  refine same_trace u v ?_
  intro d hd hw
  rw [eu d hw,ev d hw]
  have hpq := extreme_tail hp hq.1 hm hd hw
  have hqp := extreme_tail hq hp.1 (meet_symm hm) hd hw
  by_cases hr : right = true
  · rw [ite_eq_left hr] at hpq hqp
    exact le_antisymm hqp hpq
  · rw [ite_eq_right hr] at hpq hqp
    exact le_antisymm hpq hqp

end TetrominoDeposition.Shells.CuttingPlanarity
