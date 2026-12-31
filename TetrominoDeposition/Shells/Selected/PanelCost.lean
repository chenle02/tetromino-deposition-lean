/-
Le Chen. Closing a panel over a launch can only decrease its cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PanelFaces
public import TetrominoDeposition.Shells.Diameter.SpliceSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (splice_cost_split splice_restrict splice_cost_zero splice_cost splice_cost_sum)

variable {X : AxisZ} {p : History} {a b c : Layer}

private lemma panel_decision (d : Decision) (hd : d.Allowed) : 0 ≤ d.reward := by
  obtain ⟨t,z,i⟩ := d
  cases z with
  | none => exact le_rfl
  | some j =>
    change 0 ≤ Graphical.weight (Cell.cell j.2) 0 i
    rw [(Cell.cell_data j.2).2.2 i hd]
    split <;> simp

private lemma panel_rewards (ds : List Decision) (h : ∀ d ∈ ds, d.Allowed) :
    0 ≤ (ds.map Decision.reward).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (panel_decision d (h d List.mem_cons_self))
      (ih fun e he => h e (List.mem_cons_of_mem _ he))

lemma panel_close (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (he : time c = time b) (v : ℝ) :
    (p.restrict a c).cost v ≤ (p.restrict a b).cost v := by
  have hv := (splice_restrict h hp hb hc ⟨hw.1.trans hab,hbc,hw.2.2⟩).1.1
  have hn : 0 ≤ (p.restrict b c).reward :=
    panel_rewards _ fun d hd => (hv.2.2.2.2.1 d hd).1
  rw [splice_cost_split h hp ha hb hc hw hab hbc]
  refine add_le_of_nonpos_right ?_
  have ht : (p.restrict b c).duration = 0 := sub_eq_zero.mpr he
  rw [History.cost,ht,mul_zero]
  exact sub_nonpos.mpr (by exact_mod_cast hn)

lemma panel_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {n : ℕ}
    (h₀ : p.first = f 0) (hn : p.last = f n) (v : ℝ) :
    (∑ j ∈ Finset.range n, (p.restrict (f j) (f (j+1))).cost v) = p.cost v := by
  have hw : p.Within (f 0) (f n) := ⟨h₀.le,hf (Nat.zero_le n),hn.ge⟩
  have ha : p.On none (f 0) := ⟨hl _,hw.1,hw.2.1.trans hw.2.2⟩
  have hb : p.On none (f n) := ⟨hl _,hw.1.trans hw.2.1,hw.2.2⟩
  rw [splice_cost_sum h hp hf hl hw,splice_cost h hp (hl _) (hl _) hw,h₀,hn,
    splice_cost_zero h hp ha,splice_cost_zero h hp hb,zero_add,add_zero]

end TetrominoDeposition.Shells.Selected
