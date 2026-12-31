/-
Le Chen. T:sh-order, I10f. Payment and confinement for one prescribed launch. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Sh.Anchor.Insert
public import TetrominoDeposition.Shells.Lines.Finish
public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open CuttingPlanarity

variable {n : Counts} {a b : Layer} {p q : History} {i k : ℤ} {t : Time} {J : Set ℤ}

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay,Bar.historyReward,History.join,add_div]

def earns (k : ℤ) : ℝ := if k = 0 then 1 else 3/4

lemma earns_bounds (k : ℤ) : 3/4 ≤ earns k ∧ earns k ≤ 1 := by
  unfold earns
  split <;> norm_num

lemma table (k : ℤ) (hk : |k| ≤ 1) :
    ((weight (1,true) 0 k : ℤ) : ℝ)/4 = earns k := by
  rw [abs_le] at hk
  obtain rfl|rfl|rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · rw [show weight (1,true) 0 (-1) = 3 by decide]
    norm_num [earns]
  · rw [show weight (1,true) 0 0 = 4 by decide]
    norm_num [earns]
  · rw [show weight (1,true) 0 1 = 3 by decide]
    norm_num [earns]

lemma action (hn : regular n) (hab : Span a b) (hp : path n a b p)
    {d : Decision} (hd : d ∈ p.steps) :
    |d.move| ≤ 1 ∧ ((Bar.actionReward d : ℤ) : ℝ)/4 = earns d.move := by
  obtain ⟨_,_,_,_,_,hz⟩ := Anchor.step_info hn hab hp hd
  have ha := (hp.1.2.2.2.2.1 d hd).1
  have hm : |d.move| ≤ 1 := by
    simp [Decision.Allowed,hz,(Cell.cell_data true).2.1] at ha
    rw [abs_le]
    omega
  exact ⟨hm,by rw [Bar.actionReward,hz]; exact table _ hm⟩

lemma pay_bounds (hn : regular n) (hab : Span a b) (hp : path n a b p) :
    (3/4 : ℝ) * p.steps.length ≤ pay p ∧ pay p ≤ p.steps.length := by
  have hd := fun d h => (action hn hab hp (d := d) h).2
  unfold pay Bar.historyReward
  generalize p.steps = l at hd ⊢
  induction l with
  | nil => simp
  | cons d l ih =>
    have h := hd d List.mem_cons_self
    obtain ⟨h₁,h₂⟩ := earns_bounds d.move
    obtain ⟨h₃,h₄⟩ := ih fun e he => hd _ (List.mem_cons_of_mem _ he)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.cast_add,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

lemma still (hn : regular n) (hab : Span a b) (i : ℤ) :
    ∃ p, path n a b p ∧ p.start = i ∧ p.finish = i ∧ (∀ c, p.site c = i) ∧ 0 ≤ pay p := by
  obtain ⟨p,⟨hp,hs,hf⟩,hsite,_⟩ :=
    Lines.still (Anchor.axis_regular hn) hab.1 hab.2.1 hab.2.2.1 i 0
  exact ⟨p,hp,hs,hf,hsite,le_trans (by positivity) (pay_bounds hn hab hp).1⟩

lemma jump (hn : regular n) (hr : ring n i t) (hk : |k| ≤ 1) (hi : i ∈ J)
    (hj : i+k ∈ J) : ∃ p, path n (pre t) (post t) p ∧ p.start = i ∧ p.finish = i+k ∧
      p.Confined none J ∧ pay p = earns k := by
  have hp := Anchor.step_path hn hr k hk
  have he := finish_delta hp.1
  simp only [CuttingPlanarity.delta,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  refine ⟨_,hp,rfl,he,?_,?_⟩
  · intro c hc
    rcases Selected.layer_dichotomy (-(t:ℝ)) hc.1 with h|h
    · rw [le_antisymm h hc.2.1]
      exact (congrArg (· ∈ J) (site_initial hp.1)).mpr hi
    · rw [le_antisymm hc.2.2 h]
      exact (congrArg (· ∈ J) he).mpr hj
  · simpa only [pay,Bar.historyReward,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Bar.actionReward] using table k hk

lemma lead (hn : regular n) (ha : IsLayer none a) (hat : a ≤ pre t)
    (hr : ring n i t) (hk : |k| ≤ 1) (hi : i ∈ J) (hj : i+k ∈ J) :
    ∃ p, path n a (post t) p ∧ p.start = i ∧ p.finish = i+k ∧ p.Confined none J ∧
      earns k ≤ pay p := by
  obtain ⟨p,hp,hs,hf,hsite,hp0⟩ := still hn
    (show Span a (pre t) from ⟨ha,.inl rfl,hat,(Anchor.pre_le_post t).trans (Anchor.post_zero t)⟩) i
  obtain ⟨q,hq,hs',hf',hJ,he⟩ := jump hn hr hk hi hj
  have h := hf.trans hs'.symm
  refine ⟨_,(Anchor.glue hp hq h).1,hs,(Anchor.glue hp hq h).2.1.trans hf',
    Interior.cyl_join (cutting _) hp hq h (fun c _ => (hsite c).symm ▸ hi) hJ,?_⟩
  rw [pay_join,he]
  exact le_add_of_nonneg_left hp0

end TetrominoDeposition.Sh.Upright.LocalBox
