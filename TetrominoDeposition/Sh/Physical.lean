/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.IncomingTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

/-- The constant-map construction of Bar.edgeInputs works for any fixed mark. -/
theorem physicalInputs : PhysicalInputs.{u} := by
  intro S _ P _ N h g _
  refine ⟨h, measurable_const, indepFun_const_right _ _, ?_, fun _ => ?_⟩
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℤ × ℕ)
    have hi := h.2.2.1.precomp (Int.ofNat_injective.comp hf)
    exact hi.comp (fun _ _ => g) (fun _ => measurable_const)
  · exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

/-- Compare the two maxima over the same routes, as in Cell.zero_real_flat. -/
lemma flat_real {n : Counts} (hn : good n) (m : Marks) (t : Time) (z : ℤ) :
    ((flow raise n m 0 0 t z : ℕ) : ℝ) = flow realStep n m 0 (fun _ => 0) t z := by
  have hi := (path_formula hn m 0 t bot_le z).2.1 (0 : Profile ℕ)
  have hr := profile_max (b:=m) (s:=0) (t:=t) (y:=z) hn (fun _ => 0)
  apply le_antisymm
  · obtain ⟨p,hp,he⟩ := hi.1
    have h := hr.2 (mem_image_of_mem (offer (fun _ => 0)) hp)
    simp only [Pi.zero_apply,Nat.cast_zero,zero_add] at he
    simpa only [offer,zero_add,he,Int.cast_natCast] using h
  · obtain ⟨p,hp,he⟩ := hr.1
    have h := hi.2 (mem_image_of_mem
      (fun p : List ℤ × ℤ × ℤ => ((0:Profile ℕ) p.2.1 : ℤ) + p.2.2) hp)
    simp only [Pi.zero_apply,Nat.cast_zero,zero_add] at h
    rw [←he]
    simp only [offer,zero_add]
    exact_mod_cast h

theorem physicalScores : PhysicalScores := by
  intro n hn g _ t i
  refine ⟨affine_height hn _ t i, ?_⟩
  rw [flat_real hn]
  simpa only [zero_mul,sub_zero] using affine_height hn (fun _ => g) t i 0

end TetrominoDeposition.Sh
