/-
Le Chen. T:sh-order, I14b, I14c. The cost of the bar on joined and
restricted paths. The bar form of Shells.Variables.PathCost and Instant.
-/
module

public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Shells.Variables.PathCost
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Cell (AxisZ)
open Shells Shells.Variables

variable {X : AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp only [pay,Bar.historyReward,History.join,List.map_append,List.sum_append,Int.cast_add]
  ring

lemma cost_join (v : ℝ) (h : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  rw [cost,cost,cost,pay_join]
  simp only [History.duration,History.join,h]
  ring

lemma cost_split (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a p.last) :=
  (congrArg (cost v) (hc.2.1 p o hp a ha)).symm.trans (cost_join v rfl)

lemma cut_cost (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hc' : p.On o c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On o b := ⟨hb.1,hab,hbc⟩
  rw [cost_split hc hv h v]
  change cost v ((p.restrict a c).restrict a b) + cost v ((p.restrict a c).restrict b c) = _
  rw [Variables.cut_cut hc hp ha hc' le_rfl hab hbc,
    Variables.cut_cut hc hp ha hc' hab hbc le_rfl]

/-- An allowed action pays 0, 3 or 4. -/
lemma action_bound {d : Decision} (h : d.Allowed) :
    0 ≤ Bar.actionReward d ∧ Bar.actionReward d ≤ 4 := by
  unfold Decision.Allowed at h
  unfold Bar.actionReward
  cases he : d.tag with
  | none => simp
  | some z =>
    rw [he] at h
    change d.move ∈ Graphical.readers (Cell.cell z.2) at h
    rw [(Cell.cell_data z.2).2.1] at h
    generalize d.move = m at h ⊢
    rcases z with ⟨i,e⟩
    cases e
    · simp only [Bool.false_eq_true,ite_false,Finset.mem_singleton] at h
      subst h
      change 0 ≤ Graphical.weight (1,false) 0 0 ∧ Graphical.weight (1,false) 0 0 ≤ 4
      decide
    · simp only [ite_true,Finset.mem_insert,Finset.mem_singleton] at h
      have key : ∀ m ∈ ({-1,0,1} : Finset ℤ),
          0 ≤ Graphical.weight (1,true) 0 m ∧ Graphical.weight (1,true) 0 m ≤ 4 := by decide
      exact key m (by simpa using h)

lemma list_pay {L : List Decision} (h : ∀ d ∈ L, d.Allowed) :
    0 ≤ (L.map Bar.actionReward).sum ∧ (L.map Bar.actionReward).sum ≤ 4*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := action_bound (h a (by simp))
    have hh := ih fun d hd => h d (by simp [hd])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

lemma pay_nonneg (hp : p.Valid X o) : 0 ≤ pay p :=
  div_nonneg (by exact_mod_cast (list_pay fun d hd => (hp.2.2.2.2.1 d hd).1).1) (by norm_num)

lemma instant (hp : p.Valid X o) (ht : time p.first = time p.last) (v : ℝ) :
    |(p.finish:ℝ) - p.start| ≤ 2 ∧ |cost v p| ≤ 2 := by
  refine ⟨(Variables.instant hp ht v).1,?_⟩
  have hn : (p.steps.length : ℤ) ≤ 2 := by exact_mod_cast Variables.instant_length hp ht
  have hz := list_pay fun d hd => (hp.2.2.2.2.1 d hd).1
  have h1 : (0:ℝ) ≤ Bar.historyReward p := by exact_mod_cast hz.1
  have h2 : (Bar.historyReward p : ℝ) ≤ 8 := by
    have : Bar.historyReward p ≤ 8 := by unfold Bar.historyReward; omega
    exact_mod_cast this
  rw [cost,History.duration,ht,sub_self,mul_zero,zero_sub,abs_neg,pay,
    abs_of_nonneg (by positivity)]
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
