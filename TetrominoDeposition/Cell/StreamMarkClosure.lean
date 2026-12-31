/-
Le Chen. Reading candidate marks in each stream's own launch order. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.FairMask

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t : Time} {e : Bool} {k j : ℕ}

lemma compress_law (h : richMask K) (e : Bool) (ρ : unitInterval) :
    MeasurePreserving (compress K e) (coinLaw ρ) (coinLaw ρ) := by
  refine ⟨compress_fixed K e,?_⟩
  have he := ((coin_iid ρ).precomp (fullIndex_inj h e)).map_fun_eq_infinitePi_map
      (fun z => measurable_pi_apply (fullIndex K e z))
  have hm (z : ℤ × ℕ) : (coinLaw ρ).map (fun B => B (fullIndex K e z)) =
      bernoulliMeasure true false ρ := (coin_eval ρ _).map_eq
  simp_rw [hm] at he
  exact he

lemma compress_pair (h : richMask K) (ρ : unitInterval) :
    MeasurePreserving (fun B => (compress K true B,compress K false B))
      (coinLaw ρ) ((coinLaw ρ).prod (coinLaw ρ)) := by
  have h₁ := compress_law h true ρ
  have h₂ := compress_law h false ρ
  have hi : IndepFun (compress K true) (compress K false) (coinLaw ρ) :=
    (regroup (B:=id) measurable_id (coin_iid ρ) (K:=fun _ => ℤ × ℕ)
      (fullIndex K) (fullIndex_joint h)).indepFun (by decide : true ≠ false)
  exact ⟨h₁.measurable.prodMk h₂.measurable,by
    rw [hi.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable,
      h₁.map_eq,h₂.map_eq]⟩

theorem streamMarks : StreamMarks := by
  refine ⟨compress_meas,?_,rich_mask_ae,fun _ h => compress_pair h⟩
  intro n hn K e B i t hr
  exact congrArg (fun j => B (i,j)) (slot_of_launch hn K e hr)

end TetrominoDeposition.Cell
