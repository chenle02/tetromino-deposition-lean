/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PrescribedSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma two_roundings {L D : ℝ} (hD : 1 ≤ D) (X : ℝ) :
    ∃ y : ℤ, ∀ x ∈ Icc X (X+D),
      x - y ∈ Icc L (L+D) ∨ x - ((y+1:ℤ):ℝ) ∈ Icc L (L+D) := by
  refine ⟨⌊X-L⌋,?_⟩
  intro x hx
  have h := Int.floor_le (X-L)
  have h' := Int.lt_floor_add_one (X-L)
  by_cases hi : x - (⌊X-L⌋:ℝ) ≤ L+D
  · exact .inl ⟨by linarith only [hx.1,h],hi⟩
  right
  rw [Int.cast_add,Int.cast_one]
  exact ⟨by linarith only [hi,hD],by linarith only [hx.2,h']⟩

lemma two_outputs (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < (s:ℝ)) (he : a ≤ e) (X : ℝ) :
    ∃ y : ℤ, ∃ F : ℤ → ℤ, ∀ z : ℤ, (z:ℝ) ∈ Icc X (X+width v a s w e) →
      (F z = y ∨ F z = y+1) ∧ tiltLoss v a s ((z:ℝ)-F z) w ≤ e := by
  have ha := (abs_nonneg w).trans_lt hw
  have he' := ha.trans_le he
  have hD := (one_le_div ha).mpr he
  obtain ⟨y,hy⟩ := two_roundings (hD.trans (width_lower hv hf hw hs he')) X
    (L:=sInf (allowed v a s w e))
  let F := fun z : ℤ => if tiltLoss v a s ((z:ℝ)-y) w ≤ e then y else y+1
  refine ⟨y,F,?_⟩
  intro z hz
  have h := hy z hz
  simp only [width,add_sub_cancel] at h
  simp only [← allowed_interval hv hf hw hs he',loss_iff hv ha] at h
  unfold F
  split
  · next hl => exact ⟨.inl rfl,hl⟩
  next hl => exact ⟨.inr rfl,h.resolve_left hl⟩

end Chord

end TetrominoDeposition.Cell
