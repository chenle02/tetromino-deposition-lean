/-
Le Chen. The end of the proof: one tuple of constants for the seven
clauses at every positive fraction. The quadratic bounds and the fluctuation come from the
cube by the theorems of G5. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Order.Tails
public import TetrominoDeposition.Mix.Order.Variance
import TetrominoDeposition.Mix.DyadicClosure
import TetrominoDeposition.Mix.Merge

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Order

universe u

/-- **T:mix-order at 0 < α ≤ 1** from the inputs and the two consequences proved in G5. -/
theorem positive_of (hS : UniformScale.{u}) (hK : UniformCube.{u}) (hV : UniformDeviation.{u})
    (hD : UniformDisplacement.{u}) (hL : UniformLoss.{u}) (hQ : UniformQuadratic.{u})
    (hF : UniformFluctuation.{u}) : PositiveOrder.{u} := by
  obtain ⟨c1, C1, p1, k1⟩ := clause_one hF
  obtain ⟨c2, C2, h₀, p2, ph, k2⟩ := gain_at hQ
  obtain ⟨c3, C3, s₀, p3, p3', hs, k3⟩ := flat_bounds hS hK hV hD hL
  let c := min c1 (min c2 c3)
  let C := max (c + 1) (max C1 (max C2 C3))
  have hc : 0 < c := lt_min p1 (lt_min p2 p3)
  have a1 : c ≤ c1 := min_le_left _ _
  have a2 : c ≤ c2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : c ≤ c3 := (min_le_right _ _).trans (min_le_right _ _)
  have hC : c < C := (lt_add_one c).trans_le (le_max_left _ _)
  have b1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : C2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b3 : C3 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have K1 := k1.weaken a1 b1
  have K2 (α : unitInterval) (hα : 0 < (α : ℝ)) : SpeedGainAt.{u} α c C h₀ := by
    obtain ⟨g, hg, k⟩ := k2 α hα
    exact ⟨g, hg, fun v hv => widen a2 b2 (sq_nonneg v) (k v hv)⟩
  have K3 : FlatBounds.{u} c C s₀ := by
    intro S _ X s h
    obtain ⟨d, f, t⟩ := k3 S X s h
    have hb : 0 ≤ s ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    refine ⟨widen a3 b3 hb d, widen a3 b3 hb f, fun a ha => (t a ha).trans ?_⟩
    refine mul_le_mul b3 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hc.trans hC).le
    exact mul_le_mul_of_nonneg_right (neg_le_neg a3) ha.le
  exact ⟨c, C, s₀, h₀, hc, hC, hs, ph, K1, fun α hα => variance_at K1 hα, K2,
    fun α hα => gain_physical hα (K2 α hα), fun α hα => deficit_at hα K3,
    fun α hα => tail_at hα K3, norm_at hc hs K3⟩

/-- Unit Z1 once G5 gives the slopes and the fluctuation from the cube. -/
theorem orderSupply_of (hQ : QuadraticSupply.{u}) (hF : FluctuationSupply.{u}) :
    OrderSupply.{u} :=
  fun hS hK hV hD hL => positive_of hS hK hV hD hL (hQ hS hK) (hF hS hV hK)

end TetrominoDeposition.Mix.Order

/-- **Unit Z1**: T:mix-order at every fraction 0 < α ≤ 1, from the five inputs. -/
theorem TetrominoDeposition.Mix.orderSupply.{u} : TetrominoDeposition.Mix.OrderSupply.{u} :=
  Order.orderSupply_of quadraticSupply fluctuationSupply
