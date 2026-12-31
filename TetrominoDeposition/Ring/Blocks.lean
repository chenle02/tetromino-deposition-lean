/-
Le Chen. A deterministic cut of the independent launch stream. Book, Chapters 1 and 4.
-/
module

public import TetrominoDeposition.Ring.PairLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

variable {E : Type}

lemma prefix_list (z : ℕ → E) (n : ℕ) :
    (List.range n).map z = List.ofFn (fun i : Fin n => z i.val) := by
  apply List.ext_getElem <;> simp

lemma blocks_list (z : ℕ → E) (m n : ℕ) :
    (List.range (m+n)).map z =
      List.ofFn (fun i : Fin m => z i.val) ++ List.ofFn (fun i : Fin n => z (m+i.val)) := by
  rw [prefix_list]
  exact List.ofFn_add

variable [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ν : Measure E} {Z : Ω → ℕ → E}

/-- The second block starts at index m. Either block may be empty. -/
lemma IID.blocks_law (h : IID P ν Z) (m n : ℕ) :
    HasLaw (fun ω => ((fun i : Fin m => Z ω i.val), fun i : Fin n => Z ω (m+i.val)))
      ((Measure.pi fun _ : Fin m => ν).prod (Measure.pi fun _ : Fin n => ν)) P := by
  have : IsProbabilityMeasure P := h.2.1.isProbabilityMeasure
  have hs : Disjoint (Iio m) (Ici m) :=
    Set.disjoint_left.mpr fun x hl hr => not_lt_of_ge (show m ≤ x from hr) (show x < m from hl)
  let f := fun x : Iio m → E => fun i : Fin m => x ⟨i.val,i.isLt⟩
  let g := fun x : Ici m → E => fun i : Fin n => x ⟨m + i.val,Nat.le_add_right _ _⟩
  have mf : Measurable f := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i.val,i.isLt⟩ : Iio m)
  have mg : Measurable g := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨m + i.val,Nat.le_add_right _ _⟩ : Ici m)
  have hi : IndepFun (fun ω (i : Fin m) => Z ω i.val)
      (fun ω (i : Fin n) => Z ω (m+i.val)) P :=
    (h.2.1.indepFun_set _ _ hs (fun _ => h.1.eval)).comp mf mg
  have hj : iIndepFun (fun i : Fin n => fun ω => Z ω (m+i.val)) P :=
    h.2.1.precomp (g := fun i : Fin n => m + i.val)
      (fun _ _ e => Fin.val_injective (Nat.add_left_cancel e))
  exact hi.hasLaw_prod (h.prefix_law m) (hj.hasLaw_pi fun i => h.2.2 (m+i.val))

end TetrominoDeposition.Ring
