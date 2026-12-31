/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.WordValue
public import TetrominoDeposition.Cell.PassageClosure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

lemma sup_three (a b c : ℝ) : sSup ({a,b,c} : Set ℝ) = max a (max b c) := by
  rw [csSup_insert (by simp) (by simp), csSup_insert (by simp) (by simp), csSup_singleton]

lemma step_cell (ρ : ℝ) (e : Bool) (h : Profile ℝ) : step ρ (cell e) 0 h =
    if e then max (h 0 + 1) (max (h (-1) + ρ) (h 1 + ρ)) else h 0 + 1 := by
  have hw := (cell_data e).2.2
  have h0 := hw 0 (by rw [(cell_data e).2.1]; split <;> simp)
  unfold step realStep
  rw [(cell_data e).2.1]
  cases e
  · simp [h0]
  · have hl := hw (-1) (by simp [(cell_data true).2.1])
    have hr := hw 1 (by simp [(cell_data true).2.1])
    norm_num [hl,hr,h0,sup_three,max_left_comm]

lemma reward_append (ρ : ℝ) (a d : List ℤ) :
    reward ρ (a ++ d) = reward ρ a + reward ρ d := by
  simp only [reward,List.count_append,List.length_append,Nat.cast_add]
  ring

lemma reward_bounds (hρ : ρ ∈ Icc (0 : ℝ) 1) (cs : List ℤ) :
    ρ * (cs.length : ℝ) ≤ reward ρ cs ∧ reward ρ cs ≤ cs.length := by
  have h : (cs.count 0 : ℝ) ≤ cs.length := by exact_mod_cast List.count_le_length
  unfold reward
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hρ.2 (Nat.cast_nonneg (α := ℝ) (cs.count 0))]
  · linarith [mul_le_mul_of_nonneg_right hρ.2 (sub_nonneg.mpr h)]

theorem wordLaw : WordLaw := by
  intro ρ hρ
  refine ⟨step_cell ρ, ?_⟩
  rintro n b s y w cs x _ ⟨⟨q,h⟩,rfl⟩
  have hval := route_value h
  simp only [wordValue,Prod.mk.injEq] at hval
  exact ⟨hval.2.1,(cell_size h).1,reward_bounds hρ cs⟩

lemma values_finite (hn : good n) (hst : s ≤ t) :
    (valuesAt ρ n b s t x y).Finite := by
  apply (((path_formula hn (marks b) s t hst y).1).image fun p => reward ρ p.1).subset
  rintro _ ⟨cs,⟨q,h⟩,rfl⟩
  exact ⟨(cs,x,q),h,rfl⟩

lemma best_bot :
    best ρ n b s t x y = ⊥ ↔ valuesAt ρ n b s t x y = ∅ := by
  unfold best
  dsimp only
  split
  · next h => simp [h.ne_empty]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

lemma best_coe (hn : good n) (hst : s ≤ t) :
    best ρ n b s t x y = ↑v ↔ IsGreatest (valuesAt ρ n b s t x y) v := by
  unfold best
  dsimp only
  constructor
  · split
    · next h =>
      intro he
      rw [← WithBot.coe_inj.mp he]
      exact h.isGreatest_csSup (values_finite hn hst)
    · simp
  · intro h
    rw [ite_eq_left (show (valuesAt ρ n b s t x y).Nonempty from ⟨v,h.1⟩), h.csSup_eq]

lemma optimal (hn : good n) (hst : s ≤ t) (h : best ρ n b s t x y ≠ ⊥) :
    ∃ v : ℝ, best ρ n b s t x y = ↑v ∧ v ∈ valuesAt ρ n b s t x y := by
  obtain ⟨v,eq⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨v,eq.symm,((best_coe hn hst).mp eq.symm).1⟩

lemma le_best (hn : good n) (hst : s ≤ t) (hv : v ∈ valuesAt ρ n b s t x y) :
    (v : WithBot ℝ) ≤ best ρ n b s t x y := by
  unfold best
  dsimp only
  have h : (valuesAt ρ n b s t x y).Nonempty := ⟨v,hv⟩
  rw [ite_eq_left h,WithBot.coe_le_coe]
  exact (h.isGreatest_csSup (values_finite hn hst)).2 hv

lemma best_self (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hst : s ≤ t) :
    (0 : WithBot ℝ) ≤ best ρ n b s t y y := by
  obtain ⟨cs,q,h,_⟩ := self_route (flow_answer reads_raise hn (marks b) s 0 t y)
  have hv := (mul_nonneg hρ.1 (Nat.cast_nonneg (α := ℝ) cs.length)).trans (reward_bounds hρ cs).1
  rw [← WithBot.coe_zero]
  exact le_trans (WithBot.coe_le_coe.mpr hv) (le_best hn hst ⟨cs,⟨q,h⟩,rfl⟩)

lemma best_instant (hn : good n) :
    best ρ n b s s x y = if x = y then 0 else ⊥ := by
  split
  · next h =>
    subst x
    rw [← WithBot.coe_zero, best_coe hn le_rfl]
    refine ⟨⟨[],⟨0,.stop (fun _ hv => (hv.1.not_ge hv.2).elim)⟩, by simp [reward]⟩,?_⟩
    rintro _ ⟨cs,⟨q,h⟩,rfl⟩
    cases h with
    | stop => simp [reward]
    | step hu => exact (hu.1.not_ge hu.2).elim
  · next h =>
    rw [best_bot,← not_nonempty_iff_eq_empty]
    rintro ⟨_,cs,⟨q,hcs⟩,_⟩
    exact h (route_same_time hcs).1

end TetrominoDeposition.Sh
