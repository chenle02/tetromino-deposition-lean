/- Le Chen. Transfer of the Poisson variance at each fixed time. Book, Chapters 5 and 12. -/
module

public import TetrominoDeposition.LineVariance.LineModelProof
public import TetrominoDeposition.LineVariance.CenteredCouplingProof
public import TetrominoDeposition.LineVariance.TransferCount
public import TetrominoDeposition.LineVariance.TransferLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring Transfer

universe u

/-- Separate the transfer from the construction of the model and coupling. -/
theorem transfer_of_coupling (model : LineModel.{u}) (coupling : CenteredCoupling.{u}) :
    PoissonVarianceTransfer.{u} := by
  intro μ _ Ω _ P _ N B h t
  have hm := ((model.2 μ).2.2 Ω P N B h).2.1 t 0
  obtain ⟨hl,he⟩ := coupling.2 μ Ω P N B h t
  let H (i : ℕ) (ω : Ω) := coupledHeight (i+9) (N ω) (B ω) t
  let G (ω : Ω) := (lineHeight (N ω) (B ω) t 0 : ℝ)
  have mean : Tendsto (fun i => ∫ ω, H i ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
    simpa only [pow_one] using moments hm hl he 1
  have sq : Tendsto (fun i => ∫ ω, H i ω ^ 2 ∂P) atTop (𝓝 (∫ ω, G ω ^ 2 ∂P)) :=
    moments hm hl he 2
  have lg : MemLp G 2 P := hm.power 2 (by simp)
  change Tendsto _ atTop (𝓝 (variance G P))
  rw [variance_eq_sub lg]
  refine (sq.sub (mean.pow 2)).congr' (Eventually.of_forall fun i => ?_)
  have law := hl (i+9) (by omega)
  have l2 : MemLp (H i) 2 P :=
    clockColumn_l2 (fits_width (by omega : 9 ≤ i+9) μ) law.2.2.1 law.1 law.2.2.2 law.2.1
  exact (variance_eq_sub l2).symm.trans (coupled_variance (by omega) law)

/-- G3 of T:line-variance. The transfer used by the upper and lower bounds. -/
theorem poissonVarianceTransfer : PoissonVarianceTransfer.{u} :=
  transfer_of_coupling lineModel centeredCoupling

end TetrominoDeposition.LineVariance
