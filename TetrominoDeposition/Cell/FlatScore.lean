/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.IncomingTilt
public import TetrominoDeposition.Cell.LawClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

lemma zero_real_flat {n : Counts} (hn : good n) {U : Flow ℕ} (hu : Reader U)
    (b : Bits) (t : Time) (z : ℤ) :
    (flat U n b z t : ℝ) = flow realStep n (marks b) 0 (fun _ => 0) t z := by
  have hi := ((hu.2 n hn b).2.1 0 t bot_le z).2.1 (0 : Profile ℕ)
  have hr := profile_max (b:=marks b) (s:=0) (t:=t) (y:=z) hn (fun _ => 0)
  apply le_antisymm
  · obtain ⟨p,hp,he⟩ := hi.1
    have h := hr.2 (mem_image_of_mem (offer (fun _ => 0)) hp)
    simp only [Pi.zero_apply,Nat.cast_zero,zero_add] at he
    simpa only [offer,zero_add,he,Int.cast_natCast,flat] using h
  · obtain ⟨p,hp,he⟩ := hr.1
    have h := hi.2 (mem_image_of_mem
      (fun p : List ℤ × ℤ × ℤ => ((0:Profile ℕ) p.2.1 : ℤ) + p.2.2) hp)
    simp only [Pi.zero_apply,Nat.cast_zero,zero_add] at h
    rw [←he]
    simp only [offer,zero_add,flat]
    exact_mod_cast h

lemma flat_score (h : MarkedClocks α P N B) {H : Ω → Heights} (hh : FlatSolution P N B H) :
    ∀ᵐ ω ∂P, ∀ z t, (H ω z t : ℝ) = scoreFromZero N (marks ∘ B) .output 0 z t ω := by
  obtain ⟨U,hu⟩ := reader_exists
  filter_upwards [trajectory_eq hu h hh,search_event h.1] with ω he hw
  intro z t
  rw [he,zero_real_flat hw.1 hu]
  simpa only [zero_mul,sub_zero,scoreFromZero,comp_apply] using affine_height hw.1 (marks (B ω)) t z 0

end TetrominoDeposition.Cell
