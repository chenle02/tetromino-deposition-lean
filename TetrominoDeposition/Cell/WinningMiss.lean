/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningOrdinary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

variable {p : ParentHistory} {x : TrialField}

lemma disjoint_band {h g a b : ℝ} (hl : h + b < g) :
    h ∉ Icc a (a+b) ∨ g ∉ Icc a (a+b) := by
  by_cases hv : h ∈ Icc a (a+b)
  · exact Or.inr fun hw => hl.not_ge (hw.2.trans (add_le_add_left hv.1 b))
  exact Or.inl hv

lemma pay_winner {X : Bits}
    (ho : good O.1.1) (hd : good D.1.1) (ha : good A.1.1)
    (hw : ((O,D),X) ∈ winningEdge u r T b m Λ i)
    (hm : ancestor u r T O i = 0 → ancestor u r T A i = 0)
    (hg : ancestor u r T O i = 0 →
      ∀ l, visits u O (Ioc r T) i l → (∀ z ∈ l, z.1 ∈ Λ) →
        lineValue u O T i + repeats O D X r T l ≤ lineValue u A T i) (a : ℝ) :
    (readAncestor u r T O i = 0 ∧ O ∈ offBand u T a b i) ∨
    (readAncestor u r T A i = 0 ∧ A ∈ offBand u T a b i) := by
  have hf : O ∈ fitting u r T m Λ i := hw.1
  have hi : ancestor u r T O i = 0 := by
    rw [← readAncestor_eq (p:=O) ho]
    exact hf.1
  have hx : b < (repeatValue u r T i ((O,D),X) : ℝ) := hw.2.2
  rw [repeatValue_eq hd] at hx
  have h := hg hi _ (visit_word ho u r T i) hf.2.2
  have he : lineValue u O T i - u*i + b < lineValue u A T i - u*i := by linarith
  rw [readAncestor_eq (p:=O) ho,readAncestor_eq (p:=A) ha]
  exact (disjoint_band (a:=a) he).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hm hi,h⟩)

lemma eventUnit_split {e f g : Prop} (h : e → f ∨ g) :
    eventUnit e ≤ eventUnit f + eventUnit g := by
  have h₁ := (eventUnit_bounds f).1
  have h₂ := (eventUnit_bounds g).1
  by_cases he : e
  · rw [show eventUnit e = 1 from ite_eq_left he]
    rcases h he with hf|hg
    · rw [show eventUnit f = 1 from ite_eq_left hf]
      exact le_add_of_nonneg_right h₂
    · rw [show eventUnit g = 1 from ite_eq_left hg]
      exact le_add_of_nonneg_left h₁
  rw [show eventUnit e = 0 from ite_eq_right he]
  exact add_nonneg h₁ h₂

end TetrominoDeposition.Cell
