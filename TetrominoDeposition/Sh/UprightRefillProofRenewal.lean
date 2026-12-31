/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Use one ordinary clock and one auxiliary clock for
every centre and radius. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSignals
public import TetrominoDeposition.Sh.UprightRefillProofRefilling
public import TetrominoDeposition.Sh.UprightRefillProofFilmTests
public import TetrominoDeposition.Exchange.OptionsDecent

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)
open Cell.Chord (Film frames flags)
open Films (Sees Patch)

def renew (b : Boxes Index) (j : ℕ) (a : Index) (X Y : AxisZ) : AxisZ :=
  fillBox (b.lo j a) (b.hi j a) (b.sites j a) X Y

lemma renew_eq (S : Scales) (d : Data) (D : ℝ) (j : ℕ) (a : Index) (X Y : AxisZ) :
    renew (cylinders S D) j a X Y = Films.filled (crate S d D j a) d.H 0 X Y := by
  unfold Films.filled Films.exchange
  simp only [Films.lo,Films.hi,Films.sites,crate,sub_add_cancel,Int.cast_zero,sub_zero]
  rfl

structure Renewal (S : Scales) (d : Data) (D : ℝ) (j : ℕ) (a : Index)
    (m f : Counts) (X Y : AxisZ) : Prop where
  safe : Safe X Y
  search : FiniteSearch (renew (cylinders S D) j a X Y)
  see : ∀ n, (crate S d D j a).Filled m f n → Sees d.H 0 n (renew (cylinders S D) j a X Y)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma renewals (hc : Clocks P N) (S : Scales) (d : Data) (D : ℝ) :
    ∃ X : Ω × Ω → AxisZ, MeasurePreserving X (P.prod P) (clockLaw P N) ∧
      ∀ᵐ x ∂P.prod P, ∀ j a, ∀ᵐ y ∂P.prod P,
        Renewal S d D j a (N x.2) (N y.2) (X x) (X y) := by
  obtain ⟨μ,hμ,hm,-⟩ := Cell.Chord.build_model (Mix.ZeroTails.all_sticky hc)
  obtain ⟨f,hf,hsee⟩ := Films.realize hc hm d.H 0
  refine ⟨Films.read ∘ f,?_,ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ?_⟩
  · unfold clockLaw
    rw [Films.records hm hc]
    exact (Films.read_law hm).comp hf
  let Q := crate S d D j a
  let b := cylinders S D
  have hp : ∀ᵐ x ∂P.prod P, ∀ᵐ y ∂P.prod P, Patch Q d.H 0 (Films.read (f x)) (Films.read (f y)) :=
    Measure.ae_ae_of_ae_prod ((hf.prod hf).quasiMeasurePreserving.ae (Films.patch_ae hm Q d.H 0))
  have hsearch : ∀ᵐ z ∂μ.prod μ, FiniteSearch (Exchange.axis z) :=
    (LineInput.stored_pair hm).mono fun _ hz => hz.2
  have he := Decent.filling hm (b.lo j a) (b.hi j a) (b.sites j a) (A := FiniteSearch) hsearch
  filter_upwards [hp,hsee,hf.quasiMeasurePreserving.ae he] with x hx hx' hxy
  filter_upwards [hx,hsee,hf.quasiMeasurePreserving.ae hxy] with y hy hy' hsearch'
  refine ⟨hy.safe,hsearch',?_⟩
  rw [renew_eq S d]
  exact (hy.filling (Variables.radius_pos j).le hx'.1 hy'.1 hx'.2 hy'.2).2.2

end TetrominoDeposition.Sh.Upright.Refill
