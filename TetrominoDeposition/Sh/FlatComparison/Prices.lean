/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.FlatComparison.Scores
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts Gaussian
open Shells.Variables (Scales)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma price (hN : Clocks P N) (T : Time) (I : Finset ℤ) (hi : I.Nonempty)
    (f : ℤ → ℝ) (j : ℤ)
    (h : RightLaw P N T (ofOffers (FlatSide.experiment I hi f j)) j 0) :
    x P N T (ofOffers (FlatSide.experiment I hi f j)) j 0 =
      (1/2 : ℝ) * ((∫ ω, (offered I hi f (field N T ω) - field N T ω (j+1))^2 ∂P) -
        (∫ ω, (offered I hi f (field N T ω) - field N T ω j)^2 ∂P)) := by
  have he (k : ℤ) :
      (∫ ω, Vacancy.delta (N ω) T (ofOffers (FlatSide.experiment I hi f j)) (single k 0)^2 ∂P) =
        ∫ ω, (offered I hi f (field N T ω) - field N T ω k)^2 ∂P := by
    apply integral_congr_ae
    filter_upwards [(depth_and_good hN).2] with ω hn
    rw [delta_eq (N:=N) (ω:=ω) hn]
  rw [← he,← he,← h.2.2.2.2.2.1]
  ring

end TetrominoDeposition.Sh.FlatComparison
