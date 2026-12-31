/-
Le Chen. Reading candidate marks in each stream's own launch order. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MarkReader
public import TetrominoDeposition.Cell.Regroup
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t : Time} {e : Bool} {k j : ℕ}

instance (ρ : unitInterval) : IsProbabilityMeasure (coinLaw ρ) := by
  unfold coinLaw
  infer_instance

lemma coin_iid (ρ : unitInterval) :
    iIndepFun (fun j (B : Bits) => B j) (coinLaw ρ) :=
  iIndepFun_infinitePi (X:=fun _ x => x) fun _ => measurable_id

lemma coin_eval (ρ : unitInterval) (j : ℤ × ℕ) :
    MeasurePreserving (fun B : Bits => B j) (coinLaw ρ) (bernoulliMeasure true false ρ) :=
  eval_preserving _ _

def fullIndex (K : Bits) (e : Bool) (z : ℤ × ℕ) :=
  (z.1,originalSlot K e z.1 z.2)

lemma fullIndex_tag (h : richMask K) (e : Bool) (z : ℤ × ℕ) :
    K (fullIndex K e z) = e :=
  Nat.nth_mem_of_infinite (p:=fun j => K (z.1,j) = e) (h z.1 e) z.2

lemma fullIndex_inj (h : richMask K) (e : Bool) :
    Injective (fullIndex K e) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ hh
  obtain ⟨rfl,hu⟩ := Prod.mk.inj hh
  have he := Nat.nth_injective (p:=fun j => K (i,j) = e) (h i e)
  exact congrArg (Prod.mk i) (he hu)

lemma fullIndex_joint (h : richMask K) :
    Injective (fun a : Σ _ : Bool, ℤ × ℕ => fullIndex K a.1 a.2) := by
  rintro ⟨e,x⟩ ⟨d,y⟩ hh
  have he : e = d := (fullIndex_tag h e x).symm.trans
    ((congrArg K hh).trans (fullIndex_tag h d y))
  subst d
  exact congrArg (Sigma.mk e) (fullIndex_inj h e hh)

end TetrominoDeposition.Cell
