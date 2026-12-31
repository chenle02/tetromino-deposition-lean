/-
Le Chen. **L:mix-grid**, the cost between the points of a grid, from the
bounds for one pair of ages and a union over the pairs. The joins L:mix-a35 are not needed.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedSupplyTarget
public import TetrominoDeposition.Mix.GridUpper
public import TetrominoDeposition.Mix.GridLower
import TetrominoDeposition.Mix.TiltedOver
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Mix.TiltedPath
import TetrominoDeposition.Mix.TiltedCut
import TetrominoDeposition.Mix.PathShort

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell
open Shells.Dual (phi values)
open GridCost
open PathMotion (runs gain runs_score)
open TiltedVariance (cost_gain score_runs)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- On both events the least cost of a path between two sites of the window has both bounds. -/
lemma GridCost.best_cost {ω : S} (hn : good (X.N ω)) {e h B z w c C E p l : ℝ} (he : 0 ≤ e)
    (hh : 0 ≤ h) (h₁ : ω ∈ joined X e h B z w C p l) (h₂ : ω ∈ paid X e h B z w c E l) {x y : ℤ}
    (hx : |(x:ℝ) - z| ≤ w) (hy : |(y:ℝ) - z| ≤ w) :
    ∃ q : ℝ, X.HasScore e h 0 x y ω q ∧
      c * (h * phi X.speed (((x:ℝ) - y) / h)) - E * B * l ≤ h * X.speed 0 - q ∧
      h * X.speed 0 - q ≤ C * (h * phi X.speed (((x:ℝ) - y) / h)) + C * B * l ^ p := by
  obtain ⟨cs, q, hr, hq⟩ := TiltedMean.connects_run (by linarith) (h₁ x y hx hy)
  rw [add_sub_cancel_left] at hq
  obtain ⟨k, hk, k', hk', hq'⟩ := runs_score X hn he hh hr
  have hs : X.HasScore e h 0 x y ω (X.d * k' - X.drift * h) := ⟨k', hk', by ring⟩
  obtain ⟨cs', j, hr', hj, hmax⟩ := score_runs X hn he hh hs
  refine ⟨_, hs, ?_, ?_⟩
  · have h₃ := h₂ cs' x y j hr' hx hy
    rw [pathCost] at h₃
    rw [hj]
    exact h₃
  · have h₃ : X.d * (q:ℝ) ≤ X.d * j :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmax _ _ hr) X.d_pos.le
    rw [gain] at hq
    rw [hj]
    linarith

/-- **L:mix-grid.** -/
theorem gridCostSupply.{v} : GridCostSupply.{v} := by
  classical
  intro hS hW hU hC _ hJ
  obtain ⟨C, p, r₁, hC₁, hp, hr₁, hup⟩ := pair_upper hS hW hU hJ
  obtain ⟨c, E, r₂, hc, hE, hr₂, hlow⟩ := pair_lower hS hW hC
  obtain ⟨_, _, s₀, _, _, _, hS⟩ := hS
  refine ⟨c, C, C + E, p, fun m => max (max (r₁ m) (r₂ m)) s₀, hc, hC₁, by linarith, by linarith,
    fun m => (hr₁ m).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro S _ X m r A hm hr hA
  have := X.prob
  have hr₁' : r₁ m ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr₂' : r₂ m ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hrs : s₀ ≤ r := (le_max_right _ _).trans hr
  have hr₀ : 0 < r := by linarith [hr₁ m]
  obtain ⟨hfin, hlow⟩ := hlow S X m r A hm hr₂' hA
  refine ⟨hfin, fun e z he => ?_⟩
  have hl := one_le_log hm
  have hm₁ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hlen : ∀ i j : ℕ, i < j → r ≤ ((j:ℝ) - i) * r := fun i j hij => by
    have : (1:ℝ) ≤ (j:ℝ) - i := by
      have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    exact le_mul_of_one_le_left hr₀.le this
  have hex : ∀ i j : ℕ, ∃ B, i < j → IsScale X (((j:ℝ) - i) * r) B := fun i j => by
    by_cases hij : i < j
    · obtain ⟨B, hB⟩ := (hS S X _ (hrs.trans (hlen i j hij))).1.exists
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hij⟩
  choose B hB using hex
  let w := (m:ℝ) ^ 2 * A ^ 2
  let F : ℕ × ℕ → Set S := fun a => if a.1 < a.2 then
    (joined X (e + a.1 * r) (((a.2:ℝ) - a.1) * r) (B a.1 a.2) z w C p (Real.log m))ᶜ ∪
      (paid X (e + a.1 * r) (((a.2:ℝ) - a.1) * r) (B a.1 a.2) z w c E (Real.log m))ᶜ else ∅
  let I := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  have hF : ∀ a, X.law.real (F a) ≤ 2 * Real.exp (-(20 * Real.log m)) := fun a => by
    by_cases ha : a.1 < a.2
    · simp only [F, ha, ↓reduceIte]
      have he' : 0 ≤ e + a.1 * r := by positivity
      refine (measureReal_union_le _ _).trans ?_
      have k₁ := hup S X m r A _ _ (e + a.1 * r) z hm hr₁' (hlen _ _ ha) hA (hB _ _ ha) he'
      have k₂ := hlow _ _ (e + a.1 * r) z (hlen _ _ ha) (hB _ _ ha) he'
      linarith
    · simp only [F, ha, ↓reduceIte, measureReal_empty]
      positivity
  have hsub : ((gridCosts X e r A z c C (C + E) p m)ᶜ : Set S) ≤ᵐ[X.law] ⋃ a ∈ I, F a := by
    filter_upwards [TiltedVariance.ready X] with ω hω hbad
    by_contra hn
    refine hbad fun i j hij hjm h b x y hh hb hx hy => ?_
    have hrh := hlen i j hij
    have hbB : b = B i j :=
      (hS S X _ (hrs.trans hrh)).1.unique (by rw [← hh]; exact hb) (hB i j hij)
    subst hh
    rw [hbB]
    have hB₀ : 0 < B i j := by linarith [(hB i j hij).1]
    have hω' : ω ∉ F (i, j) := fun h₁ => hn <| mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, h₁⟩
    simp only [F, hij, ↓reduceIte, mem_union, mem_compl_iff, not_or, not_not] at hω'
    obtain ⟨q, hq, h₁, h₂⟩ := best_cost hω.1 (by positivity) (hr₀.le.trans hrh) hω'.1 hω'.2 hx hy
    have hlp : 0 ≤ Real.log m ^ p := by positivity
    have hll : Real.log m ≤ Real.log m ^ p := by
      have := Real.rpow_le_rpow_of_exponent_le hl (by linarith : (1:ℝ) ≤ p)
      rwa [Real.rpow_one] at this
    refine ⟨q, hq, le_trans ?_ h₁, h₂.trans ?_⟩
    · have k₁ : E * B i j * Real.log m ≤ E * B i j * Real.log m ^ p := by gcongr
      have k₂ : 0 ≤ C * B i j * Real.log m ^ p := by positivity
      linarith
    · have k₂ : 0 ≤ E * B i j * Real.log m ^ p := by positivity
      linarith
  have hm₀ : (0:ℝ) < m := by linarith
  calc X.law.real (gridCosts X e r A z c C (C + E) p m)ᶜ ≤ X.law.real (⋃ a ∈ I, F a) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ ∑ a ∈ I, X.law.real (F a) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ I, 2 * Real.exp (-(20 * Real.log m)) := Finset.sum_le_sum fun a _ => hF a
    _ = ((m:ℝ) + 1) ^ 2 * (2 * Real.exp (-(20 * Real.log m))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
        push_cast
        ring
    _ ≤ (m:ℝ) ^ (6:ℝ) * Real.exp (-(20 * Real.log m)) := by
        have k₁ : ((m:ℝ) + 1) ^ 2 * 2 ≤ m ^ 6 := by
          have k₂ : (m:ℝ) + 1 ≤ m ^ 2 := by nlinarith
          have k₃ : (2:ℝ) ≤ m ^ 2 := by nlinarith
          calc _ ≤ ((m:ℝ) ^ 2) ^ 2 * m ^ 2 := by gcongr
            _ = _ := by ring
        have k₄ : (m:ℝ) ^ (6:ℝ) = m ^ 6 := by norm_cast
        rw [k₄, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right k₁ (Real.exp_pos _).le
    _ = _ := by
        have k₁ : Real.exp (-(20 * Real.log m)) = (m:ℝ) ^ (-20:ℝ) := by
          rw [Real.rpow_def_of_pos hm₀]; congr 1; ring
        rw [k₁, ← Real.rpow_add hm₀]
        norm_num

end TetrominoDeposition.Mix
