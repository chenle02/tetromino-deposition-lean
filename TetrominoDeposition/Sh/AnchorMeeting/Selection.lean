/-
Le Chen. T:sh-order. Square words on cuts and shifted clocks. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Choice
public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins
public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

open Cell.TwoProfiles

variable {n : Counts} {u : ℝ} {r t T : Time} {y : ℤ} {w : Set Time}

lemma optimal_on (hn : good n) (u : ℝ) (ht : t ≤ T) (hi : Ioo r t ⊆ w) (ho : w ⊆ Ioc r t)
    (y : ℤ) :
    let p := selected n (anchorParents u T n) w y
    let H := xi 1 n r u
    moves 1 n full r y w p.1 p.2.1 p.1.length ∧
    ∀ cs x q, moves 1 n full r y w cs x q →
      H x + q ≤ H p.2.1 + p.1.length ∧
      (H x + q = H p.2.1 + p.1.length → p.2.1 ≤ x) := by
  intro p H
  have hw : w ⊆ Ioc r T := fun _ h => ⟨(ho h).1, (ho h).2.trans ht⟩
  have hs : ∀ i ∈ w, Ioo r i ⊆ w :=
    fun _ hi' _ h => hi ⟨h.1,h.2.trans_le (ho hi').2⟩
  have hp := selected_route hn (legal u T n) ⟨T, fun _ h => (hw h).2⟩
    (fun i h => ⟨(hw h).1,hs i h⟩) y
  refine ⟨⟨⟨_,hp⟩,(reward_one _).symm⟩, ?_⟩
  obtain ⟨v,hv⟩ := answer_exists (step 1) hn (marks full) H (w:=w) (s:=r) (t:=t)
    (fun _ h => ho h) y
  have he : total 1 H p = v := (win hn hv hw hs).1
  rw [total_one] at he
  rintro cs x q ⟨⟨z,hz⟩,rfl⟩
  have hm : (cs,x,z) ∈ paths n (marks full) r y w := hz
  rw [he]
  exact ⟨(answer_max hv hn.1).2 (mem_image_of_mem _ hm), (win hn hv hw hs).2 _ hm⟩

lemma closed_answer (hn : good n) (u : ℝ) (hr : r ≤ T) (y : ℤ) :
    Answer (step 1) n (marks full) r (xi 1 n r u) y (Ioc r T) (xi 1 n T u y) := by
  have he : xi 1 n T u = run 1 n full r (xi 1 n r u) T := run_semi hn zero_le hr
  rw [he]
  exact flow_answer (reads_step 1) hn (marks full) r (xi 1 n r u) T y

lemma closed_value (hn : good n) (u : ℝ) (hr : r ≤ T) (y : ℤ) :
    xi 1 n T u y = xi 1 n r u (anchorAncestor u r T n y) +
      (selected n (anchorParents u T n) (Ioc r T) y).1.length := by
  have he := (win hn (closed_answer hn u hr y) (Subset.refl _) fun _ h _ h' =>
    ⟨h'.1,h'.2.le.trans h.2⟩).1
  rw [total_one] at he
  exact he.symm

lemma height_shift_le (hn : good n) (u : ℝ) (T : Time) (y d : ℤ) :
    xi 1 n T u y - u*d ≤ xi 1 (shift d n) T u (y-d) := by
  obtain ⟨_, _, cs, ⟨⟨q, hq⟩, rfl⟩, he⟩ := (run_max (ρ:=1) (b:=full) (s:=0) (t:=T)
    (y:=y) hn (fun i => u*i)).1
  have hm := (run_max (ρ:=1) (b:=full) (s:=0) (t:=T) (y:=y-d)
    (good_shift hn d) (fun i => u*i)).2
  have ht := hm ⟨_, reward 1 cs, cs, ⟨⟨q,route_shift hq d⟩,rfl⟩,rfl⟩
  unfold xi
  rw [he]
  push_cast at ht
  linarith

lemma height_shift (hn : good n) (u : ℝ) (T : Time) (y d : ℤ) :
    xi 1 (shift d n) T u (y-d) = xi 1 n T u y - u*d := by
  refine le_antisymm ?_ (height_shift_le hn u T y d)
  have h := height_shift_le (good_shift hn d) u T (y-d) (-d)
  rw [shift_shift_counts, sub_neg_eq_add, sub_add_cancel, Int.cast_neg] at h
  linarith

/-- Translate the maximizing word. The target clock may have ties,
so at first we get just one inequality for the parent. -/
lemma ancestor_shift_le (hn : good n) (u : ℝ) (hr : r ≤ T) (y d : ℤ) :
    anchorAncestor u r T (shift d n) (y-d) ≤ anchorAncestor u r T n y - d := by
  let p := selected n (anchorParents u T n) (Ioc r T) y
  have hp : Route n (marks full) r y (Ioc r T) p.1 p.2.1 p.2.2 :=
    selected_route hn (legal u T n) bddAbove_Ioc
      (fun _ h => ⟨h.1, fun _ h' => ⟨h'.1,h'.2.le.trans h.2⟩⟩) y
  have hq : (p.1,p.2.1-d,p.2.2) ∈ paths (shift d n) (marks full) r (y-d) (Ioc r T) :=
    route_shift hp d
  refine (win (good_shift hn d) (closed_answer (good_shift hn d) u hr (y-d))
    (Subset.refl _) fun _ h _ h' => ⟨h'.1,h'.2.le.trans h.2⟩).2 _ hq ?_
  rw [total_one]
  dsimp only
  rw [height_shift hn, height_shift hn, closed_value hn u hr y]
  change xi 1 n r u p.2.1 - u*d + (p.1.length : ℝ) = xi 1 n r u p.2.1 + p.1.length - u*d
  ring

lemma ancestor_shift (hn : good n) (u : ℝ) (hr : r ≤ T) (y d : ℤ) :
    anchorAncestor u r T (shift d n) (y-d) = anchorAncestor u r T n y - d := by
  refine le_antisymm (ancestor_shift_le hn u hr y d) ?_
  have h := ancestor_shift_le (good_shift hn d) u hr (y-d) (-d)
  rw [shift_shift_counts, sub_neg_eq_add, sub_add_cancel] at h
  omega

lemma ancestor_mono (hn : good n) (u : ℝ) (r T : Time) : Monotone (anchorAncestor u r T n) :=
  fun _ _ h => compare_parents hn (legal u T n) (legal u T n) le_rfl bddAbove_Ioc h

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

open Graphical Cell

theorem anchorParentSelection : AnchorParentSelection := by
  intro n hn u T C
  refine ⟨Meeting.legal u T n, fun _ _ _ ht _ hi ho y => Meeting.optimal_on hn u ht hi ho y, ?_⟩
  intro r hr
  exact ⟨Meeting.ancestor_mono hn u r T, fun y => ⟨Meeting.closed_value hn u hr y,
    fun d => ⟨Meeting.height_shift hn u T y d, Meeting.ancestor_shift hn u hr y d⟩⟩⟩

end TetrominoDeposition.Sh
