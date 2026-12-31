/-
T:sh-order, unit 7. The two strict price tests, two missing-site tests and both cut
integrands. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.PriceIntProofModel

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell Exchange.PriceTable

namespace PriceIntProof

variable {X : Type*} [MeasurableSpace X] {N : X → Counts} {R : X → Time}
  {hor : Time} {l : Ordered.Offers} {B : X → ℝ}

/-- Read the same array at any measurable integer site. -/
def atSite {F : X → ℤ → WithBot ℝ} (hF : ∀ z, Model (fun x => F x z))
    {Z : X → ℤ} (hZ : Measurable Z) : Model (fun x => F x (Z x)) :=
  WbMeas.compInt Z hZ (f := fun z x => F x z) hF

/-- The strict set omits both ties with the move reward. The two rows
use different sites for the continuation, and different trial launches. -/
lemma Table.integrands (t : Table N R hor l B) {O : X → Exchange.Cut} (hO : Measurable O) :
    MeasurableSet {x | B x ∈ priceSet move (N x) edgeMarks (R x) hor l (O x)} ∧
    Measurable (fun x => priceInt stay move (N x) edgeMarks (R x) hor l (O x) (B x)) ∧
    ∀ L, Measurable (fun x => cappedInt stay move (N x) edgeMarks (R x) hor l (O x) L (B x)) := by
  have hz : Measurable (fun x => (O x).2) := hO.snd
  have hz' : Measurable (fun x => (O x).2 + 1) := hz.add_const _
  have hu : Measurable (fun x => uVal (N x) edgeMarks (R x) hor l (O x) (B x)) :=
    val_meas (atSite t.arrival hz)
  have hw : Measurable (fun x => wVal (N x) edgeMarks (R x) hor l (O x) (B x)) :=
    val_meas (atSite t.arrival hz')
  have hu' := hu.add_const move
  have hw' := hw.add_const move
  have hJ {Z : X → ℤ} (hZ : Measurable Z) :
      Model (fun x => dJ (N x) edgeMarks (R x) hor l (Z x) + (B x : WithBot ℝ)) :=
    WbMeas.compInt Z hZ (f := fun z x =>
      dJ (N x) edgeMarks (R x) hor l z + (B x : WithBot ℝ)) t.single
  refine ⟨?_, ?_⟩
  · exact (strict (hJ hz) (atSite t.list hz)).inter
      ((strict (atSite t.list hz') (hJ hz')).inter
        ((measurableSet_eq_fun hu' hw).compl.inter (measurableSet_eq_fun hw' hu).compl))
  have hc : Measurable (fun x => czVal move (N x) edgeMarks (R x) hor l (O x) (B x)) :=
    Measurable.ite (measurableSet_lt hw hu') hz' hz
  have hc' : Measurable (fun x => cz1Val move (N x) edgeMarks (R x) hor l (O x) (B x)) :=
    Measurable.ite (measurableSet_lt hu hw') (hz.sub_const 1) hz
  have hA := (hu'.min hw).add (val_meas (atSite t.cont hc))
  have hB := (hu.min hw').add (val_meas (atSite t.cont hc'))
  have hg {Z : X → ℤ} (hZ : Measurable Z) :
      Measurable (fun x => gVal stay move (N x) edgeMarks (R x) hor l (B x) (Z x)) :=
    val_meas (WbMeas.compInt Z hZ (fun z => t.best z))
  constructor
  · exact ((hA.sub (hg hz)).max measurable_const).add ((hB.sub (hg hz')).max measurable_const)
  · intro L
    have hd := continuous_abs.measurable.comp (t.price.sub (t.totalA.sub t.totalJ))
    have floor := (t.totalA.max (t.totalJ.add t.price)).sub_const L
    have h1 := (hA.sub ((hg hz).max floor)).max (measurable_const (a := (0:ℝ)))
    have h2 := (hB.sub ((hg hz').max floor)).max (measurable_const (a := (0:ℝ)))
    exact Measurable.ite (measurableSet_le hd measurable_const)
      (((measurable_const (a := L)).min h1).add ((measurable_const (a := L)).min h2))
      measurable_const

end PriceIntProof

open PriceIntProof

/-- At a fixed section the scores are constants. No random-time
measurability hypothesis is required for this part. -/
theorem priceSection : PriceSection := by
  intro n hn r hor l o
  obtain ⟨hs, hm, -⟩ := (Table.sectionAt hn r hor l).integrands
    (O := fun _ => o) measurable_const
  have hp (b : ℝ) : 0 ≤ priceInt stay move n edgeMarks r hor l o b :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨hs, hm, hp, ?_⟩
  let T := priceSpan move n edgeMarks r hor l o
  have hi : Integrable ((Icc (-T) T).indicator fun _ : ℝ => 4*T) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine Integrable.mono' hi.integrableOn hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' hs).mpr (.of_forall fun b hb => ?_)
  rw [Real.norm_of_nonneg (hp b)]
  exact priceIntLeInd n (fun _ => true) r hor l o b hn hb

end TetrominoDeposition.Bar
