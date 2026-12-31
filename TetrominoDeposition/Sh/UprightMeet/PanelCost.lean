/-
Le Chen. T:sh-order, I10i V.2. A closed panel includes a possible extra launch. Book,
Chapter 20. Adapts Shells.Selected.PanelCost.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelPay
public import TetrominoDeposition.Shells.Selected.PanelFaces

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (splice_restrict)

variable {X : AxisZ} {p : History} {a b c : Layer}

private lemma panel_action (d : Decision) (hd : d.Allowed) : 0 ≤ Bar.actionReward d := by
  obtain ⟨t,z,i⟩ := d
  cases z with
  | none => exact le_rfl
  | some j =>
    have h (e : Bool) : ∀ u ∈ Graphical.readers (Cell.cell e),
        0 ≤ Graphical.weight (1,e) 0 u := by
      cases e <;> decide
    exact h j.2 i hd

private lemma panel_reward (ds : List Decision) (h : ∀ d ∈ ds, d.Allowed) :
    0 ≤ (ds.map Bar.actionReward).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (panel_action d (h d List.mem_cons_self))
      (ih fun e he => h e (List.mem_cons_of_mem _ he))

lemma panel_close (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (he : time c = time b) (v : ℝ) :
    cost v (p.restrict a c) ≤ cost v (p.restrict a b) := by
  have hv := (splice_restrict h hp hb hc ⟨hw.1.trans hab,hbc,hw.2.2⟩).1.1
  have hn : 0 ≤ Bar.historyReward (p.restrict b c) :=
    panel_reward _ fun d hd => (hv.2.2.2.2.1 d hd).1
  rw [cost_split h hp ha hb hc hw hab hbc]
  refine add_le_of_nonpos_right ?_
  have ht : (p.restrict b c).duration = 0 := sub_eq_zero.mpr he
  rw [cost,ht,mul_zero,pay]
  exact sub_nonpos.mpr (div_nonneg (Int.cast_nonneg hn) (by norm_num))

private lemma cost_range (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {m : ℕ}
    (hw : p.Within (f 0) (f m)) (v : ℝ) :
    (∑ j ∈ Finset.range m, cost v (p.restrict (f j) (f (j+1)))) =
      cost v (p.restrict (f 0) (f m)) := by
  induction m with
  | zero =>
    have he := cost_split h hp (hl 0) (hl 0) (hl 0) hw le_rfl le_rfl v
    rw [Finset.sum_range_zero]
    exact add_left_cancel ((add_zero _).trans he)
  | succ m ih =>
    have hm := hf (Nat.zero_le m)
    have hs := hf (Nat.le_succ m)
    rw [Finset.sum_range_succ,ih ⟨hw.1,hm,hs.trans hw.2.2⟩,
      cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]

lemma panel_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {n : ℕ}
    (h₀ : p.first = f 0) (hn : p.last = f n) (v : ℝ) :
    (∑ j ∈ Finset.range n, cost v (p.restrict (f j) (f (j+1)))) = cost v p := by
  have hw : p.Within (f 0) (f n) := ⟨h₀.le,hf (Nat.zero_le n),hn.ge⟩
  rw [cost_range h hp hf hl hw,← h₀,← hn]
  have he : (p.restrict p.first p.last).steps = p.steps :=
    List.filter_eq_self.mpr fun _ hd => decide_eq_true (CuttingPlanarity.step_bounds hp hd)
  have hd : (p.restrict p.first p.last).duration = p.duration := rfl
  simp only [cost,pay,Bar.historyReward,he,hd]

end TetrominoDeposition.Sh.Upright.Trace.Meet
