/-
Le Chen. P:sh-chord, A2-ENV. Envelope for a jar. A1 supplies the scales. K2b supplies the
finite-time comparison. The convexity step is the translation in Sh.Track.Width. Book, Chapter
20. Physical time and centred tilt.
-/
module

public import TetrominoDeposition.Sh.SlopesProof
public import TetrominoDeposition.Sh.Speed.Assembly
public import TetrominoDeposition.Sh.Envelope.Existence
public import TetrominoDeposition.Sh.Envelope.Moment
public import TetrominoDeposition.Cell.SpeedConvex
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

universe u

/-- Take the least admissible constant, then apply the moment estimates at this constant. -/
theorem markEnvelope (mom : SlopeMoment.{u}) (comp : Speed.Comparison.{u}) :
    MarkEnvelope.{u} := by
  intro μ _ hμ Ω _ P _ N B h m H hH a q ha hq
  have hp : 0 < q := by linarith
  have hk := Envelope.least hp (Envelope.nonempty comp hμ h m hH ha hp)
  have hv : ConvexOn ℝ univ (centred (velocity P N B) m) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ p r hp' hr hpr
    have hv₀ : ConvexOn ℝ univ (velocity P N B) := speed_convex h .output
    have hv' := hv₀.2 (mem_univ (m+x)) (mem_univ (m+y)) hp' hr hpr
    simp only [smul_eq_mul,centred] at hv' ⊢
    rw [show m+(p*x+r*y) = p*(m+x)+r*(m+y) by
      linarith only [congrArg (fun z => m*z) hpr]]
    exact hv'
  refine ⟨_,hk,?_⟩
  intro t ht w hw z
  have hi := (lineScore_mean h z (initialWindow t) .output (m+w)).1
  have hm : AEMeasurable (markError P N B m t w z) P :=
    (hi.sub (integrable_const ((t:ℝ)*velocity P N B (m+w)))).aemeasurable
  exact mom _ (change_constant hH hk.1.1) _ hv _ _ _ _ ha hw ht hq Ω P _ hm
    (hk.1.2 t ht w hw z)

/-- A2-ENV for all probability spaces at universe level u. -/
theorem envelopeForJar : EnvelopeForJar.{u} := by
  have mom : SlopeMoment.{u} := slopeMoment slopeInterval.2.2
  exact ⟨mom,markEnvelope mom Speed.comparison⟩

end TetrominoDeposition.Sh.Link
