/- Le Chen. I1 L1–L2. Adapted from Sh/AnchorMeeting/Choice. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Setup
public import TetrominoDeposition.Cell.ParentClosure
public import TetrominoDeposition.Cell.SelectedStep

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Growth.Meeting

open Graphical Cell Cell.Retention

variable {n : Counts} {u v : ℝ} {r s t T : Time} {y x : ℤ} {w : Set Time}

lemma choice_mem (f : Profile ℝ) : barChoice f ∈ readers (cell true) := by
  unfold barChoice
  split_ifs <;> simp [(cell_data true).2.1]

/-- The offset stays with the choice when the history changes. -/
def fee (c : ℤ) : ℝ := if c = 0 then 1 else 3/4

lemma choice_extreme (f : Profile ℝ) (c : ℤ) (hc : c ∈ readers (cell true)) :
    f c + fee c ≤ f (barChoice f) + fee (barChoice f) ∧
    (f c + fee c = f (barChoice f) + fee (barChoice f) → barChoice f ≤ c) := by
  simp [(cell_data true).2.1] at hc
  unfold barChoice
  rcases hc with rfl | rfl | rfl <;> split_ifs <;> norm_num [fee] <;> grind

lemma choice_step (f : Profile ℝ) :
    step (3/4) (cell true) 0 f = f (barChoice f) + fee (barChoice f) := by
  rw [step_cell, ite_eq_left rfl]
  apply le_antisymm
  · exact max_le (choice_extreme f 0 (by decide)).1
      (max_le (choice_extreme f (-1) (by decide)).1 (choice_extreme f 1 (by decide)).1)
  · unfold barChoice
    split_ifs
    exacts [le_max_of_le_right (le_max_left _ _), le_max_left _ _,
      le_max_of_le_right (le_max_right _ _)]

lemma choice_congr {f g : Profile ℝ} (h : ∀ c ∈ readers (cell true), f c = g c) :
    barChoice f = barChoice g := by
  unfold barChoice
  rw [h (-1) (by decide), h 0 (by decide), h 1 (by decide)]

lemma legal (u : ℝ) (T : Time) (n : Counts) : Legal full (barParents u T n) :=
  fun z => choice_mem (fun c => leftLim (fun t => xi (3/4) n t u (z.1+c)) (stamp n T z))

lemma choice_at_ring (hn : regular n) (hs : ring n y s) (hst : s ≤ T) (u : ℝ) :
    barParents u T n (slotAt n y s) = barOffset u s n y := by
  unfold barParents stamp slotAt
  dsimp only
  rw [(arrival_of_ring hn hs hst).2]

lemma add_step (H : Profile ℝ) (p : List ℤ × ℤ × ℤ) (g : Mark) (j c : ℤ) :
    total (3/4) H (extend g j c p) = total (3/4) H p + fee c := by
  by_cases he : c = 0 <;> simp [total, Graphical.extend, reward, fee, he] <;> ring

/-- A subtree rooted just below a decision reads the whole sloped
history strictly before that decision, even when the cut is positive. -/
lemma prior (hn : good n) (hrs : r < s)
    (hx : Answer (step (3/4)) n (marks full) r (xi (3/4) n r u) x (Ioo r s) v) :
    leftLim (fun t => xi (3/4) n t u x) s = v := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨r,hrs⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [open_window hn.1 (marks full) x r s,
    (lt_mem_nhds hrs).filter_mono nhdsWithin_le_nhds] with t ht hrt
  exact (hx.agrees (reads_step (3/4)) hn.1
    (flow_solution (reads_step (3/4)) hn (marks full) 0 (fun i => u*i)) zero_le hrt.le ht).symm

/-- The value and the least maximizing earlier site, before taking
any supremum over endpoints. -/
def Winner (n : Counts) (u : ℝ) (r T : Time) (y : ℤ) (w : Set Time) (v : ℝ) : Prop :=
  let p := selected n (barParents u T n) w y
  let H := xi (3/4) n r u
  total (3/4) H p = v ∧
    ∀ q ∈ paths n (marks full) r y w, total (3/4) H q = v → p.2.1 ≤ q.2.1

lemma win (hn : good n)
    (hy : Answer (step (3/4)) n (marks full) r (xi (3/4) n r u) y w v)
    (hw : w ⊆ Ioc r T) (hsub : ∀ i ∈ w, Ioo r i ⊆ w) : Winner n u r T y w v := by
  have hc := legal u T n
  induction hy with
  | @leaf y w no =>
    have hp : selected n (barParents u T n) w y ∈ paths n (marks full) r y w :=
      selected_route hn hc ⟨T,fun _ hv => (hw hv).2⟩
        (fun i hv => ⟨(hw hv).1,hsub i hv⟩) _
    rw [paths_leaf no,mem_singleton_iff] at hp
    simp [Winner, hp, paths_leaf no, total, reward]
  | @node y w s i g l f child ih =>
    have he : y = i := by
      have hh := l.hit
      rwa [← l.fire.2, marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hh
    subst i
    have hg : cell true = g := l.fire.2
    subst g
    rw [sub_self]
    let C := barParents u T n
    let H := xi (3/4) n r u
    let a := barChoice f
    have hst := hw l.mem
    have hm (c : ℤ) (h : c ∈ readers (cell true)) :
        Winner n u r T (y+c) (Ioo r s) (f c) :=
      ih c h (fun _ hv => ⟨hv.1, hv.2.le.trans hst.2⟩)
        (fun _ hv _ he => ⟨he.1, he.2.trans hv.2⟩)
    have hkey : C (y,leftLim (n y) s) = a :=
      (choice_at_ring hn.1 l.fire.1 hst.2 u).trans
        (choice_congr fun c h => prior hn hst.1 (child c h))
    have eq := selected_step hn hc ⟨T,fun _ hv => (hw hv).2⟩
      (fun i hv => ⟨(hw hv).1,hsub i hv⟩) l.mem l.fire.1
      (fun _ hu h => l.maximal _ hu (cover_iff.mpr h))
    change selected n C w y = extend (cell true) 0 (C (y,leftLim (n y) s))
      (selected n C (Ioo r s) (y + C (y,leftLim (n y) s))) at eq
    rw [hkey] at eq
    unfold Winner
    dsimp only
    rw [eq, add_step, (hm a (choice_mem f)).1, choice_step]
    refine ⟨rfl, ?_⟩
    intro q hq hqv
    obtain ⟨c,hc',z,hz,hzq⟩ := l.split_path hn.1 hq
    subst q
    rw [add_step] at hqv
    have hb : total (3/4) H z ≤ f c := (answer_max (child c hc') hn.1).2 (mem_image_of_mem _ hz)
    obtain ⟨hl, ht⟩ := choice_extreme f c hc'
    have hca : f c + fee c = f a + fee a :=
      le_antisymm hl (hqv.symm.le.trans (add_le_add_left hb _))
    have heq : total (3/4) H z = f c := add_right_cancel (hqv.trans hca.symm)
    have ho := compare_parents hn hc hc le_rfl
      (show BddAbove (Ioo r s) from ⟨s,fun _ h => h.2.le⟩)
      (show y+a ≤ y+c from add_le_add_right (ht hca) _)
    exact ho.trans ((hm c hc').2 z hz heq)

end TetrominoDeposition.Sh.Upright.Growth.Meeting
