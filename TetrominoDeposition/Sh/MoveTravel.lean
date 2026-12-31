/-
Le Chen. T:sh-order: the reassignment of the clocks for the searches
with a move reward. Book, Chapter 20. The proof follows the one-cell modules of
`Cell.reassignment` and `Cell.pairedWords`. Only the cut before each ring depends on the
reward.
-/
module
public import TetrominoDeposition.Sh.MoveGainTarget
public import TetrominoDeposition.Sh.MoveWords
public import TetrominoDeposition.Cell.PairedWordsClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh

open Graphical Cell
open Cell.Competition (Race Launch Letter Label labelLaw assign boxAssign decode locateLabel
  supplied raw)

universe u

namespace MoveSearch

variable {ρ : ℝ} {d : ℤ} {L : ℕ} {p : Race} {m : ℕ}

lemma box_send_inside (h₁ : d ≤ p.cut+1) (h₂ : p.cut+1 < d+L) (z : Launch) :
    boxSend ρ d L p z = send ρ p z := by
  rcases z with ⟨_|i,e⟩
  · simp only [boxSend,Competition.box_assign_inside h₁ h₂,send]
  · rfl

lemma moved_inside {w : List Launch} (h : inside ρ d L p w) :
    moved ρ d L p w = lineWord ρ p w := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    have ⟨h₁,h₂⟩ := h [] z w rfl
    have ht : inside ρ d L (send ρ p z) w := by
      intro u a v e
      exact h (z::u) a v (by rw [e]; rfl)
    simp only [List.foldl_nil] at h₁ h₂
    rw [moved,lineWord,box_send_inside h₁ h₂,Competition.box_assign_inside h₁ h₂,ih ht]

variable [NeZero L]

/-- The labels after the reassignment, in increasing backward age. -/
def travel (ρ : ℝ) (d : ℤ) {L : ℕ} [NeZero L] :
    ∀ {m : ℕ}, Race → (Fin m → Label L) → Fin m → Label L
  | 0, _, x => x
  | _+1, p, x => Fin.cons (Competition.reroute d p (x 0))
      (travel ρ d (boxSend ρ d L p (decode d (x 0))) (fun i => x i.succ))

lemma travel_head (ρ : ℝ) (d : ℤ) (p : Race) (x : Fin (m+1) → Label L) :
    travel ρ d p x 0 = Competition.reroute d p (x 0) := by rw [travel, Fin.cons_zero]

lemma travel_tail (ρ : ℝ) (d : ℤ) (p : Race) (x : Fin (m+1) → Label L) (i : Fin m) :
    travel ρ d p x i.succ =
      travel ρ d (boxSend ρ d L p (decode d (x 0))) (fun j => x j.succ) i := by
  rw [travel,Fin.cons_succ]

lemma travel_inj (ρ : ℝ) (d : ℤ) (p : Race) :
    Injective (travel (L := L) (m := m) ρ d p) := by
  induction m generalizing p with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y he
    have hz := congrFun he 0
    rw [travel_head,travel_head] at hz
    have f := Competition.reroute_inj d p hz
    have g : (fun i : Fin m => x i.succ) = fun i => y i.succ := by
      apply ih (boxSend ρ d L p (decode d (x 0)))
      funext i
      rw [← travel_tail,he,travel_tail,f]
    funext i
    exact Fin.cases f (congrFun g) i

lemma travel_marks (ρ : ℝ) (d : ℤ) (p : Race) (x : Fin m → Label L) (i : Fin m) :
    (travel ρ d p x i).2 = (x i).2 := by
  induction m generalizing p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [travel_head]; rfl
    | succ i => rw [travel_tail]; exact ih _ _ _

lemma travel_labels (ρ : ℝ) (d : ℤ) (p : Race) (x : Fin m → Label L) :
    (List.ofFn (travel ρ d p x)).map (locateLabel d) =
      moved ρ d L p ((List.ofFn x).map (decode d)) := by
  induction m generalizing p with
  | zero => simp [moved]
  | succ m ih =>
    simp only [List.ofFn_succ, List.map_cons, moved, travel_head, travel_tail,
      Competition.reroute_at d p]
    rw [ih (boxSend ρ d L p (decode d (x 0)))]
    rfl

end MoveSearch

open MoveSearch

theorem moveReassignment : MoveReassignment := by
  intro ρ L _ d
  refine ⟨fun _ _ => moved_inside,fun p m => ?_⟩
  let σ : Equiv.Perm (Fin m → Label L) :=
    Equiv.ofBijective (travel ρ d p) (Finite.injective_iff_bijective.mp (travel_inj ρ d p))
  exact ⟨σ,fun x => ⟨travel_labels ρ d p x,travel_marks ρ d p x⟩,
    fun α => Competition.label_perm α σ (travel_marks ρ d p)⟩

theorem movePairedWords : MovePairedWords.{u} := by
  intro ρ d L _ t α Ω _ P _ N B h p F
  obtain ⟨mk,hx,hi,-⟩ := (lineWordLaw L).2 α Ω P _ _ (Cell.shifted_inputs h d)
  refine Competition.readAt_joint mk.eval hx.1
    (hi.comp (measurable_pi_apply t) measurable_id)
    (fun w => F (moved ρ d L p (w.map (decode d)))) (fun w => F (w.map (locateLabel d)))
    (fun m => ?_)
  obtain ⟨σ,hs,hp⟩ := (moveReassignment ρ L d).2 p m
  let g := fun x : Fin m → Label L => F ((List.ofFn x).map (locateLabel d))
  rw [Competition.back_section hx,Competition.back_section hx]
  have eq : (fun x : Fin m → Label L => F (moved ρ d L p ((List.ofFn x).map (decode d)))) =
      g ∘ σ := by
    funext x
    simp only [g,comp_apply,(hs x).1]
  rw [eq, ← Measure.map_map (measurable_of_countable g) (hp α).measurable, (hp α).map_eq]

end TetrominoDeposition.Sh
