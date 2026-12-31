/-
Le Chen. T:sh-order, I10f. Cutting at the first paid decision. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofActions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open CuttingPlanarity

variable {n : Counts} {a b : Layer} {p : History} {J : Set ℤ}

lemma start_mem (hp : path n a b p) (hc : p.Confined none J) : p.start ∈ J := by
  rw [← site_initial hp.1]
  exact hc _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩

/-- The first step on an ordinary path uses a real ring even if
it has zero duration. The rest starts on the upper face. -/
lemma first (hn : regular n) (hab : Span a b) (hp : path n a b p)
    (hc : p.Confined none J) {d : Decision} {l : List Decision} (head : p.steps = d :: l) :
    ∃ t : Time, a ≤ pre t ∧ ring n p.start t ∧ |d.move| ≤ 1 ∧ Span (post t) b ∧
      ∃ r, path n (post t) b r ∧ r.Confined none J ∧ r.start = p.start + d.move ∧
        r.finish = p.finish ∧ r.steps = l ∧ pay p = earns d.move + pay r := by
  have hd : d ∈ p.steps := by rw [head]; exact List.mem_cons_self
  obtain ⟨t,h₁,h₂,hr,hpost,_⟩ := Anchor.step_info hn hab hp hd
  obtain ⟨hm,hw⟩ := action hn hab hp hd
  have ord := hp.1.2.2.2.1
  have hl := (List.pairwise_cons.mp (head ▸ ord :
    (d :: l).Pairwise (fun x y => x.post < y.post))).1
  have he (e : Decision) (h : e ∈ l) : post t < e.post ∧ e.post ≤ b := by
    have hd' : e ∈ p.steps := by rw [head]; exact List.mem_cons_of_mem _ h
    exact ⟨hpost.symm.trans_lt (hl e h),(step_bounds hp.1 hd').2.trans_eq hp.2.2⟩
  have hpre : p.site (pre t) = p.start := by
    have h : past p.steps (pre t) = [] := by
      rw [head]
      refine List.filter_eq_nil_iff.mpr fun e h => ?_
      rw [decide_eq_true_eq]
      rcases List.mem_cons.mp h with rfl|h
      · exact (lt_of_lt_of_eq (pre_lt_post _) hpost.symm).not_ge
      exact ((Anchor.pre_le_post t).trans_lt (he e h).1).not_ge
    rw [site_delta ord,h]
    simp [CuttingPlanarity.delta]
  have hsite : p.site (post t) = p.start + d.move := by
    have hnil : past l (post t) = [] := List.filter_eq_nil_iff.mpr fun e h => by
      rw [decide_eq_true_eq]
      exact (he e h).1.not_ge
    rw [site_delta ord,head]
    unfold past at hnil ⊢
    simp [hpost,hnil,CuttingPlanarity.delta]
  rw [hpre] at hr
  have hc' : a ≤ post t := h₁.trans (Anchor.pre_le_post t)
  have hs : Span (post t) b := ⟨.inr (.inl rfl),hab.2.1,h₂,hab.2.2.2⟩
  have hcut := Anchor.cut_path hp hs.1 ⟨hc',h₂⟩
  have hkeep : (p.restrict (post t) b).steps = l := by
    simp only [History.restrict,head,List.filter_cons,hpost,lt_self_iff_false,
      false_and,decide_false,Bool.false_eq_true,ite_false]
    exact List.filter_eq_self.mpr fun e h => decide_eq_true (he e h)
  refine ⟨t,h₁,hr,hm,hs,_,hcut.2.1,Interior.cyl_restrict (cutting _) hp.1 hc hs.1
    hab.2.1 ⟨hp.2.1.trans_le hc',h₂,hp.2.2.symm.le⟩,hsite,hcut.2.2.2.2,hkeep,?_⟩
  simp only [pay,Bar.historyReward,head,hkeep,List.map_cons,List.sum_cons,Int.cast_add]
  linarith

end TetrominoDeposition.Sh.Upright.LocalBox
