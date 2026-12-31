/- Le Chen. I6. Adapted from Sh/Lower/Room. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Vacancy
public import TetrominoDeposition.Sh.UprightLower.Carry
public import TetrominoDeposition.Cell.ExtraGainTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {j y a d : ℤ} {s x : ℝ} {L : ℕ} {A B V : List Launch}

lemma push_letter (d : ℤ) (L : ℕ) (y : ℤ) (a : ℝ) (A : List Launch) (z : Launch) :
    state d L y a (A ++ [z]) = MoveSearch.boxSend (3/4) d L (state d L y a A) z := by
  simp only [state,List.foldl_append,List.foldl_cons,List.foldl_nil]

lemma read_skip {z : Launch} (hz : z.1 ≠ some j) (W : List Launch) :
    read (keepOrdinary (z::W)) j = read (keepOrdinary W) j := by
  obtain ⟨_|i,e⟩ := z
  · rfl
  · exact ite_eq_right (show j ≠ i from fun h => hz (congrArg some h.symm))

lemma held_gain [NeZero L] (hd : MoveDuality) (hg : MoveGain) (hy : 1 ≤ y)
    (hl : d ≤ j+1) (hu : j ≤ d+L-1)
    (hb : ∀ z ∈ B, z.1 ≠ some j ∧ z.1 ≠ some (j+1))
    (hv : Held (state d L y (price a) A) j s)
    (hx : s + read (keepOrdinary (B ++ (none,true)::V)) j = x)
    (hc : read (keepOrdinary (A ++ (B ++ (none,true)::V))) 0 = x)
    (ht : flatTie y a (keepOrdinary (A ++ (B ++ (none,true)::V)))) :
    3/4 ≤ MoveSearch.gain (3/4) d L y 0 (price a) (A ++ (B ++ (none,true)::V)) := by
  induction B generalizing A with
  | nil =>
    have hw : A ++ ([] ++ (none,true)::V) = (A ++ [(none,true)]) ++ V := by simp
    rw [hw] at ht hc ⊢
    refine pay_ahead hd hg hy ht hc ?_
    rw [push_letter]
    have ho := state_dom hg hy (price a) d L A
    change s + read (keepOrdinary V) j = x at hx
    rw [← hx]
    refine ⟨j,?_,?_⟩
    · rw [WithBot.coe_add]
      exact add_le_add hv.near le_rfl
    · rw [add_right_comm,WithBot.coe_add]
      exact add_le_add (hv.launch ho hl hu) le_rfl
  | cons z B ih =>
    have hz := hb z List.mem_cons_self
    have hw : A ++ (z::B ++ (none,true)::V) = (A ++ [z]) ++ (B ++ (none,true)::V) := by simp
    rw [hw] at ht hc ⊢
    rw [List.cons_append,read_skip hz.1] at hx
    exact ih (fun w h => hb w (List.mem_cons_of_mem _ h))
      (by rw [push_letter]; exact hv.skip hz) hx hc ht

lemma room_gain [NeZero L] (hd : MoveDuality) (hg : MoveGain) (hy : 1 ≤ y)
    (hl : d ≤ j+1) (hu : j ≤ d+L-1)
    (hv : Held (state d L y (price a) A) j s) (hr : room j V)
    (hx : s + read (keepOrdinary V) j = read (keepOrdinary (A++V)) 0)
    (ht : flatTie y a (keepOrdinary (A++V))) :
    3/4 ≤ MoveSearch.gain (3/4) d L y 0 (price a) (A++V) := by
  obtain ⟨U,W,C,e,rfl,hw⟩ := hr
  have eq : U ++ (none,e) :: (W ++ (none,true) :: C) =
      (U ++ (none,e) :: W) ++ (none,true) :: C := by simp
  rw [eq] at hx ht ⊢
  refine held_gain hd hg hy hl hu ?_ hv hx rfl ht
  intro z hz
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with hz|rfl|hz
  · exact hw _ (List.mem_append_left _ hz)
  · exact ⟨by simp,by simp⟩
  · exact hw _ (List.mem_append_right _ hz)

end TetrominoDeposition.Sh.Upright.Ties
