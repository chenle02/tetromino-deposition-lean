/-
Le Chen. L:mix-a33: E:mix-44. A path pays for all its displacements on M
pieces of equal length.
-/
module

public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.PathCost.Bins
public import TetrominoDeposition.Mix.PathCost.Cuts
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

universe v

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus (expMomentBound)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The constant of one piece: a bound for the sum over the next bin. -/
def pieceSum (c C : ℝ) : ℝ := max 1 (expMomentBound C c (c/2) * binSum (c/2/4))

lemma pieceSum_ge (c C : ℝ) : 1 ≤ pieceSum c C := le_max_left _ _

lemma gain_total (r A : ℝ) (m : ℕ) (k : ℕ → ℤ) :
    ∑ i ∈ Finset.range m, gain X r (k i) / A =
      -(pathCost X (m * r) (∑ i ∈ Finset.range m, k i) / A) := by
  rw [← Finset.sum_div, ← neg_div]
  congr 1
  simp only [gain, pathCost, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, Int.cast_sum]
  ring

/-- Every path that starts in one of the bins of F has, up to one event, a bounded sum of its gain
and of half of the prices of its displacements on the m pieces. -/
theorem pieces_tail {r A c C : ℝ} (hr : 0 ≤ r) (hA₀ : 0 < A) (hA : 1 ≤ A ^ 2) (hc : 0 < c)
    (hC : 0 < C) (h : PieceTail X r A c C) {e : ℝ} (he : 0 ≤ e) (m : ℕ) (F : Finset ℤ) (z : ℝ) :
    X.law.real {ω | ∃ (cs : List ℤ) (x y q : ℤ), pathOn X e (m * r) ω cs x y q ∧
      binOf (A ^ 2) y ∈ F ∧ ∃ (b : ℕ → Bool) (p : ℕ → ℤ),
        (∀ i ≤ m, siteOn X e (m * r) ω cs x y q (i * r) (b i) (p i)) ∧
        z ≤ c/2 * ((∑ i ∈ Finset.range m, |(p (i+1) : ℝ) - p i|) / (4 * A ^ 2) -
          pathCost X (m * r) q / A)} ≤
      F.card * (pieceSum c C ^ m * Real.exp (-z)) := by
  have hη : 0 < c/2/4 := by positivity
  have hrow (a : ℤ) : ∑' b, ENNReal.ofReal (expMomentBound C c (c/2)) *
      ENNReal.ofReal (binPrice (c/2/4) (a - b)) ≤ ENNReal.ofReal (pieceSum c C) := by
    rw [ENNReal.tsum_mul_left, binPrice_tsum hη, ← ENNReal.ofReal_mul' (binSum_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine le_trans ?_ (chain_tail (X := X) (pieceWeight_meas r A (c/2) hA) he hr
    (zero_le_one.trans (pieceSum_ge c C))
    (fun e' he' a b => pieceWeight_mean hr hA₀ hA hc hC h he' a b) hrow m F z)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1, quiet_grid X e r] with ω hω hq
  rintro ⟨cs, x, y, q, hp, hy, b, p, hs, hz⟩
  obtain ⟨h₀, -, k, hk, hi⟩ := sites_chain hω.1.1 he hr hq hp hs
  refine ⟨binOf (A ^ 2) y, hy, ?_⟩
  have h1 := le_chain (X := X) (pieceWeight X r A (c/2) hA) e r m (fun i => binOf (A ^ 2) (p i)) ω
  simp only [h₀] at h1
  refine le_trans ?_ h1
  have h2 : ENNReal.ofReal (Real.exp (c/2 * ((∑ i ∈ Finset.range m, |(p (i+1) : ℝ) - p i|) /
      (4 * A ^ 2) - pathCost X (m * r) q / A))) = ∏ i ∈ Finset.range m,
        ENNReal.ofReal (Real.exp (c/2 * (gain X r (k i) / A +
          |(p (i+1) : ℝ) - p i| / (4 * A ^ 2)))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, gain_total, hk, Finset.sum_div]
    congr 3
    ring
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hz)).trans (h2.le.trans ?_)
  refine Finset.prod_le_prod fun i him => ?_
  obtain ⟨l, hl⟩ := hi i (Finset.mem_range.1 him)
  exact piece_le_weight hω.1 (add_nonneg he (mul_nonneg (Nat.cast_nonneg _) hr)) hr hA₀ hA
    (half_pos hc).le hl

/-- The choice of the constant K: the number of first bins, the sum J ^ m and the tail u. -/
lemma count_absorb {θ J D u N : ℝ} {m : ℕ} (hθ : 0 < θ) (hJ : 1 ≤ J) (hD : 1 ≤ D) (hu : 1 ≤ u)
    (hm : 1 ≤ m) (hN : N ≤ 2 * D * m) :
    N * (J ^ m * Real.exp (-(θ * (((4 + Real.log J)/θ + 1) * (1 + Real.log D) * (m + u))))) ≤
      Real.exp (-u) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.log_nonneg hJ
  have hL := Real.log_nonneg hD
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h3 : (m:ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m:ℝ)]
  have h4 : J ^ m = Real.exp (m * Real.log J) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have h5 : N ≤ Real.exp (1 + Real.log D + m) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    refine hN.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 (by linarith)) h3 (by positivity)
      (by positivity))
  refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
  rw [h4, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h6 : θ * (((4 + Real.log J)/θ + 1) * (1 + Real.log D) * (m + u)) =
      (4 + Real.log J + θ) * ((1 + Real.log D) * (m + u)) := by
    field_simp
  rw [h6]
  have h7 : m + u + Real.log D ≤ (1 + Real.log D) * (m + u) := by nlinarith
  have h8 : 0 ≤ m + u + Real.log D := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 + Real.log J + θ by positivity)
  have h10 : (4 + Real.log J) * (m + u + Real.log D) ≤
      (4 + Real.log J + θ) * (m + u + Real.log D) :=
    mul_le_mul_of_nonneg_right (by linarith) h8
  have h11 : 0 ≤ Real.log J * (u + Real.log D) := by positivity
  linarith

/-- **E:mix-44.** -/
theorem uniformCostPieces (HD : UniformDisplacement.{v}) : UniformCostPieces.{v} := by
  obtain ⟨_, c, C, _, hc, hC, H⟩ := HD
  refine ⟨(4 + Real.log (pieceSum c C))/(c/2) + 1, 1, ?_, le_rfl, ?_⟩
  · have := Real.log_nonneg (pieceSum_ge c C)
    have : 0 ≤ (4 + Real.log (pieceSum c C))/(c/2) := by positivity
    linarith
  intro S _ X r A D e u M F hr hA hD he hu hM hF
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have hA₂ : 1 ≤ A ^ 2 := one_le_pow₀ hA.1
  have hT : PieceTail X r A c C := (H S X r A hr hA).1
  set K := ((4 + Real.log (pieceSum c C))/(c/2) + 1) * (1 + Real.log D) with hK
  let F' : Finset ℤ := F.image (fun a => ⌊a / A ^ 2⌋) ∪ F.image (fun a => ⌊a / A ^ 2⌋ + 1)
  have hF' : (F'.card : ℝ) ≤ 2 * D * M := by
    have h1 : F'.card ≤ F.card + F.card := (Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
    have h2 : (F'.card : ℝ) ≤ F.card + F.card := by exact_mod_cast h1
    linarith
  refine le_trans (measureReal_mono (fun ω hω => ?_)) ((pieces_tail (zero_le_one.trans hr) hA₀ hA₂
    hc hC hT he M F' (c/2 * (K * (M + u)))).trans
      (count_absorb (half_pos hc) (pieceSum_ge c C) hD hu hM hF'))
  simp only [paysPieces, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨cs, x, y, q, hp, ⟨a, ha, h1, h2⟩, b, p, hs, hlt⟩ := hω
  refine ⟨cs, x, y, q, hp, ?_, b, p, hs, mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
  rcases bin_near (by positivity) h1 h2 with h3 | h3
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, h3.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, h3.symm⟩)

end TetrominoDeposition.Mix.PathCost
