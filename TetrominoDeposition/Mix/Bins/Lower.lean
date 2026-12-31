/-
Le Chen. The lower half of L:mix-bins: no path between the two bins is cheaper than the dual
cost by more than ξ M A. A finite grid of slopes is used, each with its bound from E:mix-51.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Windows
public import TetrominoDeposition.Mix.TiltedTarget
import TetrominoDeposition.Cell.QuietCut

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Shells.Dual (phi)

universe v

/-- The bounds at all slopes of the grid give the bound with φ. -/
lemma cost_of_grid {S : Type v} [MeasurableSpace S] {X : Diagram S} {r A Q P₀ M ξ K d δ : ℝ}
    {n : ℕ} (h : Slopes X r A Q P₀) (hM : 0 < M) (hδ : 0 < δ) (hn : n * δ = P₀)
    (hδQ : δ * Q ≤ ξ / 2) (hd : |d| ≤ Q * (M * A ^ 2))
    (hk : ∀ k : ℤ, |k| ≤ n → k * δ / A * d - K ≤
      M * r * X.speed (k * δ / A) + ξ / 2 * M * A - M * r * X.speed 0) :
    M * r * phi X.speed (-d / (M * r)) - ξ * M * A ≤ K := by
  have hA := h.A_pos
  have hr := h.r_pos
  have hMA : 0 < M * A := by positivity
  set w := d / (M * A ^ 2) with hw
  have hwQ : |w| ≤ Q := by
    rw [hw, abs_div, abs_of_pos (show 0 < M * A ^ 2 by positivity), div_le_iff₀ (by positivity)]
    exact hd
  have h1 : r * phi X.speed (-w * A ^ 2 / r) ≤ (K / (M * A) + ξ) * A := by
    refine h.phi_le fun p => ?_
    obtain ⟨k, hkn, hp⟩ := h.round hδ hn hwQ (-p)
    rw [gain_neg] at hp
    have h2 : k * δ * w - gainOf X r A (k * δ) =
        (k * δ / A * d - (M * r * X.speed (k * δ / A) - M * r * X.speed 0)) / (M * A) := by
      rw [hw]
      unfold gainOf
      field_simp
    have h3 : k * δ * w - gainOf X r A (k * δ) ≤ K / (M * A) + ξ / 2 := by
      rw [h2, div_le_iff₀ hMA]
      have h4 : (K / (M * A) + ξ / 2) * (M * A) = K + ξ / 2 * M * A := by field_simp
      rw [h4]
      linarith [hk k hkn]
    linarith
  have h5 : -w * A ^ 2 / r = -d / (M * r) := by
    rw [hw]
    field_simp
  rw [h5] at h1
  have h6 := mul_le_mul_of_nonneg_left h1 hM.le
  have h7 : M * ((K / (M * A) + ξ) * A) = K + ξ * M * A := by field_simp
  rw [h7] at h6
  linarith

theorem lower (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HB : UniformTiltedBound.{v})
    {D ξ : ℝ} (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A M e z₁ z₂ : ℝ), r₀ ≤ r → M₀ ≤ M →
        IsScale X r A → 0 ≤ e → |z₁ - z₂| ≤ D * M * A ^ 2 →
          X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ A ^ 2 → |(y:ℝ) - z₁| ≤ A ^ 2 →
            CostsAtLeast X e (e + M * r) x y
              (M * r * phi X.speed (((x:ℝ) - y) / (M * r)) - ξ * M * A) ω} ≤
            C * Real.exp (-(c * M)) := by
  obtain ⟨P₀, r₁, hP₀, hr₁, hgrow⟩ := growth HS HP (Q := D + 2) (by linarith)
  obtain ⟨c, C, M₀, r₂, hc, hC, hM₀, hr₂, hb⟩ := HB 2 P₀ (ξ / 2) two_pos (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (P₀ * (2 * (D + 2)) / ξ))
  have hn1 : (1:ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  set δ := P₀ / n with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : (n:ℝ) * δ = P₀ := by rw [hδ]; field_simp
  have hδQ : δ * (D + 2) ≤ ξ / 2 := by
    have h1 := (div_le_iff₀ hξ).1 ((le_max_right _ _).trans hn)
    have h2 : δ * (D + 2) = P₀ * (2 * (D + 2)) / (2 * n) := by
      rw [hδ]
      field_simp
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  let F : Finset ℤ := Finset.Icc (-(n:ℤ)) n
  refine ⟨(F.card + 1) * C, c, M₀, max r₁ r₂, by positivity, hc, hM₀, hr₁.trans (le_max_left _ _),
    fun S _ X r A M e z₁ z₂ hr hM hA he hz => ?_⟩
  have hsl := hgrow S X r A ((le_max_left _ _).trans hr) hA
  have hA0 := hsl.A_pos
  have hr0 := hsl.r_pos
  have hM1 : 1 ≤ M := hM₀.trans hM
  have hM0 : 0 < M := by linarith
  have hMr : 0 ≤ M * r := by positivity
  have hW : A ^ 2 ≤ M * A ^ 2 := le_mul_of_one_le_left (by positivity) hM1
  let E : ℤ → Set S := fun k => {ω | ∃ y : ℤ, |(y:ℝ) - z₂| ≤ 2 * M * A ^ 2 / 2 ∧
    M * r * X.speed (k * δ / A) + ξ / 2 * M * A < X.score e (M * r) (k * δ / A) y ω}
  have hE : ∀ k ∈ F, X.law.real (E k) ≤ C * Real.exp (-(c * M)) := by
    intro k hk
    refine hb S X M r A (k * δ) e z₂ hM ((le_max_right _ _).trans hr) hA ?_ he
    have h1 : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hk)
    rw [abs_mul, abs_of_pos hδ0, ← hnδ]
    exact mul_le_mul_of_nonneg_right h1 hδ0.le
  have incl : X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ A ^ 2 → |(y:ℝ) - z₁| ≤ A ^ 2 →
      CostsAtLeast X e (e + M * r) x y
        (M * r * phi X.speed (((x:ℝ) - y) / (M * r)) - ξ * M * A) ω} ≤
      X.law.real (⋃ k ∈ F, E k) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event X.clocks.1,
      ae_all_iff.2 fun a => quiet_at X.clocks.1 a (X.physical e),
      ae_all_iff.2 fun a => quiet_at X.clocks.1 a (X.physical (e + M * r))] with ω hω q₁ q₂ hbad
    by_contra hgood
    refine hbad fun x y hx hy w hw q V hp => ?_
    obtain ⟨cs, hrun⟩ := (piece_iff_runs hw q₁ q₂).1 ⟨V, hp⟩
    rw [add_sub_cancel_left]
    have hd : |(y:ℝ) - x| ≤ (D + 2) * (M * A ^ 2) := by
      have e₁ : (y:ℝ) - x = (y - z₁) + (z₁ - z₂) - (x - z₂) := by ring
      rw [e₁]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le ((y:ℝ) - z₁) (z₁ - z₂)
      linarith
    have h1 := cost_of_grid hsl hM0 hδ0 hnδ hδQ hd (K := pathCost X (M * r) q) fun k hk => by
      have h2 := path_pays hω.1 hω.2 he hMr (k * δ / A) hrun
      have h3 : X.score e (M * r) (k * δ / A) x ω ≤
          M * r * X.speed (k * δ / A) + ξ / 2 * M * A := by
        by_contra h4
        exact hgood (mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 hk)))
          ⟨x, by linarith, not_le.1 h4⟩)
      linarith
    rwa [neg_sub] at h1
  have h0 : 0 < C * Real.exp (-(c * M)) := by positivity
  calc _ ≤ _ := incl
    _ ≤ ∑ k ∈ F, X.law.real (E k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ F, C * Real.exp (-(c * M)) := Finset.sum_le_sum hE
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith

end TetrominoDeposition.Mix.Bins
