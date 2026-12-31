/- Le Chen. I1 L1–L2. Adapted from Sh/AnchorMeeting/Selection. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Choice
public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins
public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Growth.Meeting

open Graphical Cell Cell.Retention

open Cell.TwoProfiles

variable {n : Counts} {u : ℝ} {r t T : Time} {y : ℤ} {w : Set Time}

lemma move_mem : (3/4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num

lemma run_semi {s a : Time} {h : Profile ℝ} (hn : good n) (hsa : s ≤ a) (hat : a ≤ t) :
    run (3/4) n full s h t = run (3/4) n full a (run (3/4) n full s h a) t :=
  ((pathMaxima (3/4) move_mem).2 n hn full).1.2.1 s a t hsa hat h

lemma closed_answer (hn : good n) (u : ℝ) (hr : r ≤ T) (y : ℤ) :
    Answer (step (3/4)) n (marks full) r (xi (3/4) n r u) y (Ioc r T) (xi (3/4) n T u y) := by
  have he : xi (3/4) n T u = run (3/4) n full r (xi (3/4) n r u) T := run_semi hn zero_le hr
  rw [he]
  exact flow_answer (reads_step (3/4)) hn (marks full) r (xi (3/4) n r u) T y

lemma closed_value (hn : good n) (u : ℝ) (hr : r ≤ T) (y : ℤ) :
    xi (3/4) n T u y = xi (3/4) n r u (barAncestor u r T n y) +
      reward (3/4) (selected n (barParents u T n) (Ioc r T) y).1 := by
  have he := (win hn (closed_answer hn u hr y) (Subset.refl _) fun _ h _ h' =>
    ⟨h'.1,h'.2.le.trans h.2⟩).1
  exact he.symm

lemma height_shift_le (hn : good n) (u : ℝ) (T : Time) (y d : ℤ) :
    xi (3/4) n T u y - u*d ≤ xi (3/4) (shift d n) T u (y-d) := by
  obtain ⟨_, _, cs, ⟨⟨q, hq⟩, rfl⟩, he⟩ := (run_max (ρ:=3/4) (b:=full) (s:=0) (t:=T)
    (y:=y) hn (fun i => u*i)).1
  have hm := (run_max (ρ:=3/4) (b:=full) (s:=0) (t:=T) (y:=y-d)
    (good_shift hn d) (fun i => u*i)).2
  have ht := hm ⟨_, reward (3/4) cs, cs, ⟨⟨q,route_shift hq d⟩,rfl⟩,rfl⟩
  unfold xi
  rw [he]
  push_cast at ht
  linarith

lemma height_shift (hn : good n) (u : ℝ) (T : Time) (y d : ℤ) :
    xi (3/4) (shift d n) T u (y-d) = xi (3/4) n T u y - u*d := by
  refine le_antisymm ?_ (height_shift_le hn u T y d)
  have h := height_shift_le (good_shift hn d) u T (y-d) (-d)
  rw [shift_shift_counts, sub_neg_eq_add, sub_add_cancel, Int.cast_neg] at h
  linarith

/-- Translate the maximizing word. The target clock may have ties,
so at first we get just one inequality for the parent. -/
lemma ancestor_shift_le (hn : good n) (u : ℝ) (hr : r ≤ T) (y d : ℤ) :
    barAncestor u r T (shift d n) (y-d) ≤ barAncestor u r T n y - d := by
  let p := selected n (barParents u T n) (Ioc r T) y
  have hp : Route n (marks full) r y (Ioc r T) p.1 p.2.1 p.2.2 :=
    selected_route hn (legal u T n) bddAbove_Ioc
      (fun _ h => ⟨h.1, fun _ h' => ⟨h'.1,h'.2.le.trans h.2⟩⟩) y
  have hq : (p.1,p.2.1-d,p.2.2) ∈ paths (shift d n) (marks full) r (y-d) (Ioc r T) :=
    route_shift hp d
  refine (win (good_shift hn d) (closed_answer (good_shift hn d) u hr (y-d))
    (Subset.refl _) fun _ h _ h' => ⟨h'.1,h'.2.le.trans h.2⟩).2 _ hq ?_
  dsimp only [total]
  rw [height_shift hn, height_shift hn, closed_value hn u hr y]
  change xi (3/4) n r u p.2.1 - u*d + reward (3/4) p.1 = xi (3/4) n r u p.2.1 + reward (3/4) p.1 - u*d
  ring

lemma ancestor_shift (hn : good n) (u : ℝ) (hr : r ≤ T) (y d : ℤ) :
    barAncestor u r T (shift d n) (y-d) = barAncestor u r T n y - d := by
  refine le_antisymm (ancestor_shift_le hn u hr y d) ?_
  have h := ancestor_shift_le (good_shift hn d) u hr (y-d) (-d)
  rw [shift_shift_counts, sub_neg_eq_add, sub_add_cancel] at h
  omega

lemma ancestor_mono (hn : good n) (u : ℝ) (r T : Time) : Monotone (barAncestor u r T n) :=
  fun _ _ h => compare_parents hn (legal u T n) (legal u T n) le_rfl bddAbove_Ioc h

end TetrominoDeposition.Sh.Upright.Growth.Meeting
