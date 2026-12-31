/-
Le Chen. I10a. The upright reward on ordinary words and imposed operations.
P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Sh.Anchor.Closure
public import TetrominoDeposition.Shells.Variables.ZeroPass
public import TetrominoDeposition.Cell.DepthClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n : Counts} {a b c : Layer} {p q : History} {X : Cell.AxisZ} {o : ZeroOption}

theorem joinReward : Bar.BarRewardJoin := by
  intro p q
  simp [Bar.historyReward, History.join]

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay, joinReward p q, add_div]

lemma pay_split (hp : path n a b p) (hc : p.On none c) :
    pay p = pay (p.restrict a c) + pay (p.restrict c b) := by
  have eq := (cutting (axis n)).2.1 p none hp.1 c hc
  rw [hp.2.1, hp.2.2] at eq
  exact (congrArg pay eq).symm.trans (pay_join _ _)

lemma table (e : Bool) :
    ∀ j ∈ readers (Cell.cell e), weight (1,e) 0 j = if j = 0 then 4 else 3 := by
  cases e <;> decide

private lemma reward_count (l : List Decision) (h : ∀ d ∈ l, d.Allowed) :
    (l.map Bar.actionReward).sum = 4 * (l.countP (fun d => d.tag.isSome) : ℤ) -
      (l.countP (fun d => d.tag.isSome && d.move != 0) : ℤ) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih (fun _ he => h _ (List.mem_cons_of_mem _ he))]
    cases hz : d.tag with
    | none => simp [Bar.actionReward, hz]
    | some z =>
      rw [Decision.Allowed, hz] at hd
      have hw := table z.2 d.move hd
      by_cases he : d.move = 0 <;>
        simp [Bar.actionReward, hz, hw, he] at * <;> omega

/-- A translation is untagged, even though its offset is nonzero. -/
lemma pay_eq (hp : p.Valid X o) :
    pay p = (decisions p : ℝ) - (changes p : ℝ) / 4 := by
  have h : Bar.historyReward p = 4 * (decisions p : ℤ) - (changes p : ℤ) :=
    reward_count _ (fun d hd => (hp.2.2.2.2.1 d hd).1)
  rw [pay, h]
  push_cast
  ring

private lemma word_list (l : List Decision)
    (h : ∀ d ∈ l, ∃ i, d.tag = some (i,true) ∧ d.move ∈ readers bar) :
    ((l.map Bar.actionReward).sum : ℤ) / (4 : ℝ) = reward (3/4) (l.map Decision.move) := by
  induction l with
  | nil => simp [reward]
  | cons d l ih =>
    obtain ⟨i,he,hm⟩ := h d List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Bar.actionReward, he]
    exact cons_pay _ hm _ _ (ih (fun _ hd => h _ (List.mem_cons_of_mem _ hd)))

lemma word_pay (hn : regular n) (hab : Span a b) (hp : path n a b p) :
    pay p = reward (3/4) p.word := by
  apply word_list
  intro d hd
  obtain ⟨t,_,_,_,_,he⟩ := Anchor.step_info hn hab hp hd
  have hm := (hp.1.2.2.2.2.1 d hd).1
  rw [Decision.Allowed, he] at hm
  exact ⟨_, he, same_read ▸ (show d.move ∈ readers (Cell.cell true) from hm)⟩

lemma decisions_eq (hp : p.Valid X none) : decisions p = p.steps.length := by
  apply List.countP_eq_length.mpr
  intro d hd
  obtain ⟨_,_,_,_,he,_⟩ := ordinary_step hp hd
  simp [he]

lemma delta_le (hp : p.Valid X none) : |p.finish - p.start| ≤ (p.steps.length : ℤ) := by
  rw [finish_delta hp, add_sub_cancel_left]
  have h : ∀ d ∈ p.steps, |d.move| ≤ 1 := by
    intro d hd
    obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := ordinary_step hp hd
    exact abs_le.mpr ⟨h₁,h₂⟩
  generalize p.steps = l at *
  induction l with
  | nil => simp [CuttingPlanarity.delta]
  | cons d l ih =>
    simp only [CuttingPlanarity.delta, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have hi := ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
    exact (abs_add_le _ _).trans ((add_le_add (h d List.mem_cons_self) hi).trans_eq (add_comm _ _))

end TetrominoDeposition.Sh.Upright.PathProof
