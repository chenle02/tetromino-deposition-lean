/- Le Chen. X1b. Comparison to flat scores over the whole horizon. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Safe
public import TetrominoDeposition.Sh.VacancyLaws.Silent
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Bound
variable {D : Rows} {F H : Scores} {K r c b : ℝ} {i : ℤ}

open CuttingPlanarity
variable {n : Counts} {T : Time} {a d : Layer} {p : History}

def flat (n : Counts) (T : Time) (i : ℤ) := Sh.score 1 n full i ⟨(0,T),bot_le⟩ .output 0

lemma moves_le (hn : good n) (hs : Span a d) (hp : path n a d p) :
    |(p.finish:ℝ) - p.start| ≤ pay p := by
  have small (l : List Decision) (hl : l ⊆ p.steps) :
      |CuttingPlanarity.delta l| ≤ (l.length:ℤ) := by
    induction l with
    | nil => simp [CuttingPlanarity.delta]
    | cons z l ih =>
      obtain ⟨_,_,_,_,_,hz⟩ := step_info hn.1 hs hp (hl (show z ∈ z::l by simp))
      have h := (hp.1.2.2.2.2.1 z (hl (by simp))).1
      simp [Decision.Allowed,hz,(Cell.cell_data true).2.1] at h
      have hm : |z.move| ≤ 1 := by rw [abs_le]; omega
      have hi := ih (List.subset_of_cons_subset hl)
      simp only [CuttingPlanarity.delta,List.map_cons,List.sum_cons,List.length_cons,
        Int.natCast_add,Int.natCast_one]
      exact (abs_add_le _ _).trans (by unfold CuttingPlanarity.delta at hi; omega)
  rw [finish_delta hp.1,pay]
  push_cast
  rw [add_sub_cancel_left]
  exact_mod_cast small p.steps (by exact fun _ h => h)

lemma whole (hn : good n) (hp : path n (pre T) (post 0) p) :
    pay p ≤ flat n T p.start := by
  have ht := span_pre (show (0:Time) ≤ T from bot_le)
  have hi : pre 0 ∈ Icc (pre T) (post 0) := ⟨ht.2.2.1,pre_le_post _⟩
  obtain ⟨hl,hr,_,es,_⟩ := cut_path hp (pre_layer _ _) hi
  have e := instant_only hn.1 hr
  simp only [ring,lt_self_iff_false,false_and,ite_false] at e
  rw [pay_split hp (on_path hp (pre_layer _ _) hi),e.2,add_zero]
  obtain ⟨v,hv,hm⟩ := cont_max hn ht p.start
  rw [continuation_eq hn (show (0:Time) ≤ T from bot_le),WithBot.coe_eq_coe] at hv
  exact (hm.2 ⟨_,hl,es,rfl⟩).trans_eq hv.symm

lemma nonneg_pay (p : History) : 0 ≤ pay p := by unfold pay; positivity

lemma prefix_bound (hn : good n) (A : Sources) (hc : IsLayer none d)
    (hi : d ∈ Icc (pre T) (post 0))
    (ha : ∀ k, |(A.site k:ℝ)| + |A.offer k| + |flat n T (A.site k)| ≤ K) :
    safe (arrival n A (pre T) d) K K := by
  intro i v he
  obtain ⟨u,p,hu,hp,⟨k,hk,rfl⟩,rfl⟩ :=
    attained hn A (show arrival n A (pre T) d i ≠ ⊥ by simp [he])
  rw [hu,WithBot.coe_eq_coe] at he
  subst v
  obtain ⟨q,hq,hf⟩ := path_exists hn (show Span d (post 0) from
    ⟨hc,post_layer _ _,hi.2,le_rfl⟩) p.finish
  have h := whole hn (glue hp hq hf.symm).1
  rw [pay_join,show (p.join q).start = A.site k from hk] at h
  have hs := moves_le hn ⟨pre_layer _ _,hc,hi.1,hi.2⟩ hp
  rw [hk] at hs
  have hb := ha k
  have hv := le_abs_self (flat n T (A.site k))
  have hq' := nonneg_pay q
  constructor
  · linarith [abs_nonneg (A.offer k),abs_sub_abs_le_abs_sub (p.finish:ℝ) (A.site k)]
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (A.site k:ℝ),le_abs_self (A.offer k),
    neg_le_abs (A.offer k),nonneg_pay p,abs_nonneg (flat n T (A.site k))]

lemma suffix (hn : good n) (hc : IsLayer none d) (hi : d ∈ Icc (pre T) (post 0))
    (i : ℤ) (v : ℝ) (he : continuation n d (post 0) i = ↑v) :
    |v| ≤ |flat n T i| := by
  obtain ⟨w,hw,hm⟩ := cont_max (b := post 0) hn ⟨hc,post_layer _ _,hi.2,le_rfl⟩ i
  obtain ⟨q,hq,hf,rfl⟩ := hm.1
  rw [hw,WithBot.coe_eq_coe] at he
  subst v
  obtain ⟨p,⟨hp,hs,he⟩,_⟩ := Variables.stay (axis_regular hn.1)
    (pre_layer _ _) hc hi.1 i 0
  have h := whole hn (glue hp hq (he.trans hf.symm)).1
  rw [pay_join,show (p.join q).start = i from hs] at h
  rw [abs_of_nonneg (nonneg_pay q)]
  linarith [nonneg_pay p,le_abs_self (flat n T i)]

end Bound

end TetrominoDeposition.Sh.Vacancy
