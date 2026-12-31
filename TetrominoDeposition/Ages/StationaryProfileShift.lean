/-
Le Chen. Moving both outputs together cancels the change of pin. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryProfileInput
public import TetrominoDeposition.Ages.PinnedInputDef
import TetrominoDeposition.Graphical.Space
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}

lemma profile_evolve_zero (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i : ℤ) :
    X.evolve t 0 ω i = X.score 0 t 0 i ω := by
  obtain ⟨hb,x,q,hq,he⟩ := evolve_output h hn hd t 0 i
  obtain ⟨y,hy⟩ := score_winner hn hd 0 t 0 i
  simp only [Pi.zero_apply,zero_add] at he hb
  exact le_antisymm (he.trans_le (hq.le_score hn hd)) (hb _ _ hy)

lemma profileFlow_shift (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i y : ℤ) (P : Profile ℝ) :
    X.profileFlow t y (repin (shift i P),shift i (X.N ω),shiftMarks i (marks (X.B ω))) =
      X.evolve t P ω (y+i) - P i := by
  let Q : Profile ℝ := fun j => P j - P i
  have hs : (fun j => repin (shift i P) j / X.d) = shift i (fun j => Q j / X.d) := by
    funext j
    simp only [repin,shift,zero_add,Q]
  have hf : X.profileFlow t y
      (repin (shift i P),shift i (X.N ω),shiftMarks i (marks (X.B ω))) =
        X.evolve t Q ω (y+i) := by
    dsimp only [profileFlow,evolve]
    rw [hs,translate_flow reads_real hn]
    rfl
  rw [hf]
  obtain ⟨hP,x,q,hq,he⟩ := evolve_output h hn hd t P (y+i)
  obtain ⟨hQ,z,b,hb,hf'⟩ := evolve_output h hn hd t Q (y+i)
  have hp := hP z b hb
  have hq' := hQ x q hq
  unfold Q at *
  linarith only [he,hf',hp,hq']

lemma profileBond_shift (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i : ℤ) (P : Profile ℝ) :
    X.profileBond t (repin (shift i P),shift i (X.N ω),shiftMarks i (marks (X.B ω))) =
      X.evolve t P ω (i+1) - X.evolve t P ω i - X.gradient 0 t 0 i ω := by
  have hz (y : ℤ) : X.profileFlow t y
      (0,shift i (X.N ω),shiftMarks i (marks (X.B ω))) = X.score 0 t 0 (y+i) ω := by
    have he : repin (shift i (0 : Profile ℝ)) = 0 := by
      funext j
      simp [repin,shift]
    simpa only [he,Pi.zero_apply,sub_zero,profile_evolve_zero h hn hd] using
      profileFlow_shift h hn hd t i y 0
  dsimp only [profileBond]
  rw [profileFlow_shift h hn hd,profileFlow_shift h hn hd,hz,hz,zero_add,add_comm (1:ℤ) i,
    X.score_diff,sub_zero]
  ring

end TetrominoDeposition.Ages.Diagram
