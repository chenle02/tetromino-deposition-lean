/-
Le Chen. The local reader agrees with the full route, including at the boundary. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedClock
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

variable {F : ClockField} {n : Counts} {b : Bits} {a T : Time} {d x y k : ℤ}
  {W : ℝ} {w U : Set Time} {cs : List ℤ}

lemma stop_inv (h : Route n (marks b) a y U [] x k) :
    y = x ∧ k = 0 ∧ ∀ v ∈ U, ¬cover n (marks b) y v := by
  cases h with
  | stop no => exact ⟨rfl,rfl,no⟩

lemma word_iff (hn : regular n) (h : Tracks F n b a T d W)
    (hc : confined W cs y) (hw : w ⊆ Ioc 0 T) (hm : moved a w U) :
    word F T cs y w x k ↔ Route n (marks b) (a+0) (y+d) U cs (x+d) k := by
  induction cs generalizing y w U k with
  | nil =>
    have hy : |(y:ℝ)| ≤ W := hc 0
    constructor
    · rintro ⟨rfl,rfl,no⟩
      refine .stop fun v hv hv' => ?_
      obtain ⟨p,hp,_⟩ := h.launch_active hn hy hw hm hv (cover_iff.mp hv')
      exact no p hp
    · intro hs
      obtain ⟨eq,hk,no⟩ := stop_inv hs
      refine ⟨add_right_cancel eq,hk,fun p hp => ?_⟩
      obtain ⟨hv,hr,_⟩ := h.active_launch hn hy hw hm hp
      exact no _ hv (cover_iff.mpr hr)
  | cons c cs ih =>
    have hy : |(y:ℝ)| ≤ W := hc 0
    have ht : confined W cs (y+c) := fun j => hc (j+1)
    have sub {p} (hp : active F T y w p) : Ioo 0 (arrive F T y p) ⊆ Ioc 0 T :=
      fun _ hv => ⟨hv.1,hv.2.le.trans (hw hp.2).2⟩
    constructor
    · rintro ⟨p,hp,last,read,l,rfl,tail⟩
      obtain ⟨hu,hr,he⟩ := h.active_launch hn hy hw hm hp
      have hf : fires n (marks b) (y+d) (a+arrive F T y p) (cell p.1) :=
        ⟨hr,congrArg cell he⟩
      have hm' : ∀ v ∈ U, cover n (marks b) (y+d) v → v ≤ a+arrive F T y p := by
        intro v hv hv'
        obtain ⟨r,hr',rfl,_⟩ := h.launch_active hn hy hw hm hv (cover_iff.mp hv')
        exact add_le_add_right (last r hr') _
      have ht' := (ih ht (sub hp) (moved_open a 0 _)).mp tail
      rw [add_right_comm y c] at ht'
      have hs := Route.step hu hf
        (show y+d-(y+d) ∈ footprint (cell p.1) by simp [(cell_data _).1]) hm' read ht'
      simpa only [sub_self] using hs
    · intro hs
      cases hs with
      | @step _ _ v i g _ _ _ l hv fire hit last read tail =>
        obtain ⟨hr,rfl⟩ := fire
        rw [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
        subst i
        obtain ⟨p,hp,he,he'⟩ := h.launch_active hn hy hw hm hv hr
        refine ⟨p,hp,?_,?_,l,?_,?_⟩
        · intro r hr'
          obtain ⟨hv',hr'',_⟩ := h.active_launch hn hy hw hm hr'
          apply (add_le_add_iff_left a).mp
          rw [he]
          exact last _ hv' (cover_iff.mpr hr'')
        · rw [he']
          exact read
        · rw [he',sub_self]
          rfl
        · apply (ih ht (sub hp) (moved_open a 0 _)).mpr
          rw [he,add_right_comm y c]
          exact tail

end Confined

end TetrominoDeposition.Ages.Diagram
