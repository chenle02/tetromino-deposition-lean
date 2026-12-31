/-
Standalone statement of AiryFdd.tendsto_flatTasepCdf_extendedSeries from Le Chen's
airy1-gumbel-lean at 3ede111e, FddMeasure/TasepScaling.lean. See Airy1GumbelContrib/LICENSE
and Airy1GumbelContrib/NOTICE.md.
-/
module

public import TetrominoDeposition.Goe.FlatAiryDefs
public import TetrominoDeposition.Goe.FlatTasepCdfDefs

@[expose] public section

open AiryFdd Filter
open scoped Topology

namespace TetrominoDeposition.Goe

/-- For every fixed finite set of observation times and every fixed threshold vector,
the flat sequential TASEP lower-orthant probabilities converge to the literal Fredholm
series of the extended Airy kernel. -/
def FlatTasepSeries : Prop :=
  ∀ (I : Finset ℝ) (x : I → ℝ),
    Tendsto (fun N : ℕ => flatTasepCdf N I x) atTop
      (𝓝 (kernelFredholmSeries (airySiteMeasure I) (airyRankCutKer I x)))

end TetrominoDeposition.Goe
