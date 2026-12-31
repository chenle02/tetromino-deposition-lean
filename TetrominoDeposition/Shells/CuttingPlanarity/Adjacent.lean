/-
Le Chen. Required steps have consecutive layers, including the two zero faces. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma pre_layer (o : ZeroOption) (t : ℝ) : IsLayer o (before t) := .inl rfl
lemma post_layer (o : ZeroOption) (t : ℝ) : IsLayer o (after t) := .inr (.inl rfl)
lemma pre_lt_post (t : ℝ) : before t < after t :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show (0:Fin 3) < 2 by decide⟩)

lemma launch_ne_zero {t : ℝ} {z : Cell.Tag} (h : Launch X t z) : t ≠ 0 := by
  rintro rfl
  simp [Launch,ring] at h

lemma ordinary_adjacent {t : ℝ} (ht : t ≠ 0) (hc : IsLayer o c)
    (h : before t < c) : after t ≤ c := by
  have hle : t ≤ time c := Prod.Lex.monotone_fst _ _ h.le
  rcases hle.eq_or_lt with he | he
  · rcases hc with hc | hc | ⟨_,hc⟩
    · exact (h.ne ((congrArg before he).trans hc.symm)).elim
    · exact ((congrArg after he).trans hc.symm).le
    · exact (ht (he.trans (congrArg time hc))).elim
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl he)

lemma required_gap {i : ℤ} {z : Option Cell.Tag} (h : Required X o i a b z) :
    IsLayer o a ∧ IsLayer o b ∧ a < b ∧ ∀ c, IsLayer o c → a < c → b ≤ c := by
  rcases h with ⟨t,e,hl,rfl,rfl,_⟩ | ⟨s,rfl,rfl,rfl,_⟩ | ⟨j,rfl,rfl,rfl,_⟩
  · exact ⟨pre_layer _ _,post_layer _ _,pre_lt_post _,fun _ hc =>
      ordinary_adjacent (launch_ne_zero hl) hc⟩
  · refine ⟨pre_layer _ _,.inr (.inr ⟨by simp,rfl⟩),?_,?_⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,by decide⟩)
    · intro c _ hc
      rcases Prod.Lex.toLex_lt_toLex.mp hc with h | ⟨h,h'⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
      · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨h,h'⟩)
  · refine ⟨.inr (.inr ⟨by simp,rfl⟩),post_layer _ _,?_,?_⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,by decide⟩)
    · intro c _ hc
      rcases Prod.Lex.toLex_lt_toLex.mp hc with h | ⟨h,h'⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
      · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨h,?_⟩)
        change (1 : Fin 3) < (ofLex c).2 at h'
        exact h'

end TetrominoDeposition.Shells.CuttingPlanarity
