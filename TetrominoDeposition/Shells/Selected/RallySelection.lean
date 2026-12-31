/-
Le Chen. Choose extremes simultaneously at a prescribed duration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {G : ℝ → Ω → ℝ} {R : Measure Ω'} {f : Ω' → AxisZ}

/-- The probability-one set is chosen before any list or offer. -/
lemma Rally.all_choices (hh : Heights P G R f)
    (hs : ∀ᵐ ω ∂R, RegularAxis (f ω) ∧ FiniteSearch (f ω))
    (hl : ∀ X, RegularAxis X → Cutting X ∧ Planarity X)
    (T : ℝ) (ht : 0 < T) : ∀ᵐ ω ∂R, Rally.Choices T (f ω) := by
  obtain ⟨_,_,hh⟩ := hh
  obtain ⟨U,hU,h⟩ := ((eventually_gt_atTop T).and hh).exists
  obtain ⟨_,_,_,hu⟩ := h 0 le_rfl
  filter_upwards [hs,hu] with ω hω hω'
  obtain ⟨hcut,hplan⟩ := hl _ hω.1
  refine Rally.choices hω.2 hplan (Rally.cut_competitors hcut ht hU ?_)
  intro x
  obtain ⟨p,hp,hx,_⟩ := (hω' x).1.1
  exact ⟨p,hp,hx⟩

theorem selection (hh : Heights P G R f)
    (hs : ∀ᵐ ω ∂R, RegularAxis (f ω) ∧ FiniteSearch (f ω))
    (hl : ∀ X, RegularAxis X → Cutting X ∧ Planarity X) :
    Selection R f := by
  intro T ht m hm site r
  filter_upwards [Rally.all_choices hh hs hl T ht] with ω hω
  exact hω m hm site r

end TetrominoDeposition.Shells.Selected
