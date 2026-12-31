/-
Le Chen. T:sh-order, I12a. Both squared gaps and the clock-time price in book units.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofPhysical
public import TetrominoDeposition.Sh.UprightFamilyProofLaws

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Both ends use the same left list and the same sample of the flat field. -/
theorem gap_square (hn : Clocks P N) (H : Time) (A : Finset ℤ) (hA : A.Nonempty)
    (f : ℤ → ℝ) (i : ℤ) :
    Integrable (fun ω => (flatGap N H A hA f i ω)^2) P ∧
      (∫ ω, barSquare A hA (fun a => 4*f a) H i (N ω) ∂P) =
      16 * ∫ ω, (flatGap N H A hA f i ω)^2 ∂P := by
  let Z := fun ω => barSquare A hA (fun a => 4*f a) H i (N ω)
  have hi : Integrable Z P := (barSquareInt _ _ _ _ _).2 Ω P N hn
  have he : Z =ᵐ[P] fun ω => 16 * (flatGap N H A hA f i ω)^2 := by
    filter_upwards [Cell.search_event hn] with ω hω
    have hs (j : ℤ) : barScore (N ω) H j =
        Cell.scoreFromZero N (fun _ => edgeMarks) .output 0 j H ω :=
      (barScoreRead.2 _ hω.1 hω.2 H j).1
    simp only [Z,barSquare,flatGap,funext hs,hs i]
    rw [FamilyProof.offered]
    ring
  refine ⟨(hi.div_const 16).congr ?_,(integral_congr_ae he).trans (integral_const_mul _ _)⟩
  filter_upwards [he] with ω hω
  change Z ω / 16 = _
  rw [hω]
  ring

theorem mass (atPrice : BarPriceAt.{u}) (units : PriceUnits) : PriceMass.{u} := by
  intro Ω _ P _ N hn H hH A hA f j hj l ν μ X
  have hi := (price_physical atPrice units hn hH A hA f j hj).1
  obtain ⟨hs,ht,he⟩ := cut_integral hi
  simp only [priceCut,sub_sub_cancel] at hs ht he
  exact ⟨(gap_square hn H A hA f j).1,(gap_square hn H A hA f (j+1)).1,hs,ht,hi,he⟩

theorem price (atPrice : BarPriceAt.{u}) (units : PriceUnits) : IntegratedPrice.{u} := by
  intro Ω _ P _ N hn H hH A hA f j hj
  obtain ⟨hi,h0,he⟩ := price_physical atPrice units hn hH A hA f j hj
  have hx := (cut_integral hi).2.2
  dsimp only at he h0
  simp only [priceCut,sub_sub_cancel] at hx he
  unfold xj
  dsimp only
  rw [hx]
  constructor
  · linarith only [h0,he]
  · rw [(gap_square hn H A hA f j).2,(gap_square hn H A hA f (j+1)).2] at he
    linarith only [he]

end TetrominoDeposition.Sh.Upright.Integrals
