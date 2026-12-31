/-
Closure of `PriceIdentitiesParam` (D1): assemble the cut, length, first-meeting count, square
price, meeting and regularity clauses on `priceFamilyP` at the explicit parameters `horFn`,
`slack`, `cell`. Target untouched.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentitiesParam.CutAndLength
public import TetrominoDeposition.Exchange.PriceIdentitiesParam.MeetingCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

/-- Theorem `priceIdentitiesParam` proving the `PriceIdentitiesParam` target. -/
theorem priceIdentitiesParam : PriceIdentitiesParam := by
  classical
  intro horFn W g slackCap siteCap cell hcell hhorAll α hα Ω _ P _ N B good hMC hGP
  let F := priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good
  have hc1 : ∀ n : ℕ, ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
      CutIdentityP P N B good (α : ℝ) (horFn n) l := by
    intro n l hlj
    exact PriceIdentity.D1.cutIdentityP_at hMC hGP hα (horFn n) (hhorAll n) l hlj
  have hc2 : ∀ n : ℕ, ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
      ∀ᵐ bp : ℝ, 0 ≤ meanChangeP P N B (horFn n) l bp ∧
        ENNReal.ofReal (α : ℝ) * ∫⁻ r in Ioo (0 : ℝ) (horFn n),
          ∫⁻ ω, (∑' z : ℤ, lengthDensP N B (horFn n) l bp r z ω) ∂P =
          ENNReal.ofReal (meanChangeP P N B (horFn n) l bp) := by
    intro n l hlj
    exact PriceIdentity.D1.lengthIdentity_at hMC hGP hα (horFn n) (hhorAll n) l hlj
  have hc3 : ∀ n : ℕ, ∀ l : Ordered.Offers, l.allowed n (W n) g →
      ∀ ω ∈ good,
        PriceIdentity.totalWinCount (N ω) (B ω) (horFn n).toNNReal l =
          (if PriceSample.MeetBy (N ω) (B ω) (horFn n).toNNReal (horFn n) l
            then (1 : ℝ≥0∞) else 0) := by
    intro n l hl
    exact PriceIdentity.D1.firstMeetingCountP_at hGP (horFn n) (hhorAll n) l (fun k => (hl.2 k).1)
  refine ⟨hc1, hc2, hc3, ?_, ?_, ?_⟩
  · intro n A hA f j hsub _ hj _ _
    have hlt : ∀ i ∈ A, i < j := fun i hi => (Finset.mem_Icc.1 (hsub hi)).2.trans_lt hj
    have hlj : ∀ k : Fin (Gaussian.FlatSide.experiment A hA f j).size,
        (Gaussian.FlatSide.experiment A hA f j).site k < j :=
      fun k => hlt _ (A.orderIsoOfFin rfl k).2
    exact PriceIdentity.D1.price_identity_of_cutP hMC hGP n hA f hlt (hhorAll n)
      (hc1 n _ hlj)
  · intro n l hl
    exact PriceIdentity.D1.meeting_lhs_eq_of_totalCountP hMC hGP hhorAll n l (hc3 n l hl)
  · intro n l
    refine ⟨D1.regularP hMC hGP hhorAll n l, ?_⟩
    intro o ω
    exact (D1.meeting_boundsP n l o ω).2

end TetrominoDeposition.Exchange
