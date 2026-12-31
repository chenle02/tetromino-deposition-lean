/-
Le Chen. A common time and sign law for the unrestricted displacement penalty. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapSignsReflect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

open Signs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

lemma gap_signs_null (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    NullMeasurableSet {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q}
      X.law := by
  obtain ⟨U,hU,he⟩ := signed_test hk ht W f pos
  exact ((hk.2.1 a ha t ht 0).aemeasurable_fst.nullMeasurableSet_preimage hU).congr
    (he a ha).symm

lemma gap_signs (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} =
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      y ≤ x ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} := by
  change X.law.real (signed X a t W f pos) = X.law.real (signed X 0 t W f true)
  refine Eq.trans (b:=X.law.real (signed X 0 t W f pos)) ?_ ?_
  · obtain ⟨U,hU,he⟩ := signed_test hk ht W f pos
    have hd := (hk.2.1 a ha t ht 0).trans (hk.2.1 0 le_rfl t ht 0).symm
    unfold Measure.real
    rw [measure_congr (he a ha),measure_congr (he 0 le_rfl)]
    exact congrArg ENNReal.toReal (hd.measure_mem_eq hU)
  · cases pos
    · exact signed_reflect X 0 t W f
    · rfl

lemma gap_signs_bound (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} ≤
    2 * X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} := by
  have hs (s : ℝ) (hs : 0 ≤ s) (b : Bool) :
      X.law.real (signed X s t W f b) = X.law.real (signed X 0 t W f true) :=
    gap_signs hk hs ht W f b
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le
    (signed X a t W f true) (signed X a t W f false)).trans ?_)
  · rintro ω ⟨x,y,hx,hy,hq⟩
    rcases le_total y x with h | h
    · exact .inl ⟨x,y,hx,hy,h,hq⟩
    · exact .inr ⟨x,y,hx,hy,h,hq⟩
  · rw [hs a ha true,hs a ha false,gap_signs hk le_rfl ht W f pos,two_mul]
    exact le_rfl

end TetrominoDeposition.Ages.Diagram
