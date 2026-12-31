/-
Le Chen. T:sh-order, I12e. Time and site coordinates at a quiet cut. Adapted from
Exchange.WindowsReads. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofRoutes

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange (movePath moveStep moveLayer moveLayer_before)
open Exchange.Windows (place place_finish place_start before_iff after_before
  Placed place_across Seg)

variable {p q : History} {s : System} {i j d : ℤ} {r t u : ℝ}

lemma place_pay : pay (place r d p) = pay p := by
  have he : (fun a => Bar.actionReward (moveStep r (Interior.shiftDecision d a))) =
      Bar.actionReward := by
    funext a
    rcases a with ⟨e,_ | ⟨x,b⟩,m⟩ <;> rfl
  simp only [pay,Bar.historyReward,place,movePath,Interior.shiftPath,List.map_map,
    Function.comp_def,he]

lemma placed (hs : Admissible s) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest) :
    Placed s.rest s.cut.2 (before (t-s.rest)) (before (u-s.rest)) (Anchor.axis s.counts) s.axis := by
  intro x i e h1 h2
  rw [before_iff] at h1
  rw [after_before] at h2
  have := hs.reads (x+s.rest) (i-s.cut.2) e (by linarith) (by linarith)
  rw [add_sub_cancel_right,sub_add_cancel] at this
  have hx : ¬0 < x := by linarith
  simp only [Launch,ite_eq_right hx,Bar.edgeAxis,Anchor.axis] at this ⊢
  exact this

lemma seg_of_past (hs : Admissible s) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest)
    (hp : Endpoints (Anchor.axis s.counts) none (before (t-s.rest)) (before (u-s.rest)) i j p) :
    Seg s t u (i-s.cut.2) (j-s.cut.2) (place s.rest s.cut.2 p) := by
  obtain ⟨hp,rfl,rfl⟩ := hp
  have := place_across hp (placed hs ht hu)
  rw [moveLayer_before,moveLayer_before,sub_add_cancel,sub_add_cancel] at this
  exact ⟨this,rfl,place_finish⟩

lemma past_of_seg (hs : Admissible s) (ht : -s.cut.1 ≤ t) (hu : u ≤ s.rest)
    (hq : Seg s t u i j q) :
    ∃ p, Endpoints (Anchor.axis s.counts) none (before (t-s.rest)) (before (u-s.rest))
      (i+s.cut.2) (j+s.cut.2) p ∧ pay p = pay q := by
  obtain ⟨hq,rfl,rfl⟩ := hq
  have h := (placed hs ht hu).symm
  rw [moveLayer_before,moveLayer_before,sub_add_cancel,sub_add_cancel] at h
  have := place_across hq h
  rw [moveLayer_before,moveLayer_before] at this
  refine ⟨_,⟨by simpa only [sub_eq_add_neg] using this,?_,?_⟩,place_pay⟩
  · rw [place_start]; ring
  · rw [place_finish]; ring

lemma clock_times (hs : Admissible s) :
    0 < s.rest ∧ s.rest.toNNReal ≤ s.hor.toNNReal ∧
    -s.cut.1 - s.rest = -((s.hor.toNNReal:Graphical.Time):ℝ) ∧
    (0:ℝ) - s.rest = -((s.rest.toNNReal:Graphical.Time):ℝ) := by
  have h : 0 < s.rest := sub_pos.mpr hs.time.2
  refine ⟨h,Real.toNNReal_le_toNNReal (sub_le_self _ hs.time.1.le),?_,?_⟩
  · rw [Real.coe_toNNReal _ (hs.time.1.trans hs.time.2).le,System.rest]
    ring
  · rw [Real.coe_toNNReal _ h.le,zero_sub]

end TetrominoDeposition.Sh.Upright.Windows
