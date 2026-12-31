/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Replacement

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {Q : Box} {m : Counts} {p : Bool → History}
  {S : Scales} {v C C₃ C₆ C₇ : ℝ}

/-- After successful replacement, intersect the common fresh event with
a local test. Neither the kept paths nor the filling require a selection.
A predicate on all valid fillings suffices for the nested step. -/
lemma Box.Works.success (hw : Q.Works P N m v C₃ p)
    (hr : ∀ f n, Q.Fresh m f → Q.Filled m f n → Q.Pass n v C₃ p →
      Q.Encounter S n v C ∧ Q.Keep m n C₆ C₇ p)
    {G : Set Ω} (hg : MeasurableSet G) (hp : 9/10 ≤ P.real G) :
    ∃ E, MeasurableSet E ∧ 4/5 ≤ P.real E ∧
      ∀ y ∈ E, y ∈ G ∧ (∃ n, Q.Filled m (N y) n) ∧
        ∀ n, Q.Filled m (N y) n → Q.Encounter S n v C ∧ Q.Keep m n C₆ C₇ p := by
  obtain ⟨F,hF,hF',h⟩ := hw
  refine ⟨G ∩ F,hg.inter hF,?_,fun y hy => ?_⟩
  · have hu := measureReal_union_le (μ := P) Gᶜ Fᶜ
    rw [← compl_inter,probReal_compl_eq_one_sub (hg.inter hF),
      probReal_compl_eq_one_sub hg,probReal_compl_eq_one_sub hF] at hu
    linarith
  · obtain ⟨hf,he,hp'⟩ := h y hy.2
    exact ⟨hy.1,he,fun n hn => hr _ n hf hn (hp' n hn)⟩

end TetrominoDeposition.Sh.Refill
