/-
Le Chen. B09 pure real algebra and telescoping triangle lemmas converting piece path bounds
into the per-factor exponential majorant for E:tt-bins.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusBinPrep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

lemma dist_over_W_le_gap_add_two {z Wp u v : ℝ} {a b : ℤ} (hWp : 0 < Wp)
    (ha1 : 0 ≤ u - zLab z Wp a) (ha2 : u - zLab z Wp a < Wp)
    (hb1 : 0 ≤ v - zLab z Wp b) (hb2 : v - zLab z Wp b < Wp) :
    |u - v| / Wp ≤ gapVal a b + 2 := by
  have hDk : ((a : ℝ) - (b : ℝ)) * Wp =
      (u - v) - ((u - zLab z Wp a) - (v - zLab z Wp b)) := by
    unfold zLab
    ring
  have hα : |(u - zLab z Wp a) - (v - zLab z Wp b)| ≤ Wp := by
    rw [abs_le]
    constructor <;> linarith
  have heq : u - v = ((a : ℝ) - (b : ℝ)) * Wp +
      ((u - zLab z Wp a) - (v - zLab z Wp b)) := by
    linarith
  have hle1 := abs_add_le (((a : ℝ) - (b : ℝ)) * Wp)
    ((u - zLab z Wp a) - (v - zLab z Wp b))
  rw [← heq, abs_mul, abs_of_pos hWp] at hle1
  have hg : |(a : ℝ) - (b : ℝ)| - 1 ≤ gapVal a b := by
    unfold gapVal
    exact le_max_left _ _
  have hdiv : |u - v| / Wp ≤ |(a : ℝ) - (b : ℝ)| + 1 := by
    apply (div_le_iff₀ hWp).mpr
    have heq2 : (|(a : ℝ) - (b : ℝ)| + 1) * Wp =
        |(a : ℝ) - (b : ℝ)| * Wp + Wp := by ring
    rw [heq2]
    exact le_trans hle1 (by linarith)
  linarith

lemma abs_sub_le_range_sum (pos : ℕ → ℝ) (k m : ℕ) (hkm : k ≤ m) :
    |pos k - pos m| ≤ ∑ j ∈ Finset.range m, |pos j - pos (j + 1)| := by
  induction m with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      simp
  | succ m ih =>
      by_cases hle : k ≤ m
      · have hIH := ih hle
        have h1 := abs_le.mp (le_refl |pos k - pos m|)
        have h2 := abs_le.mp (le_refl |pos m - pos (m + 1)|)
        have htri : |pos k - pos (m + 1)| ≤
            |pos k - pos m| + |pos m - pos (m + 1)| := by
          rw [abs_le]
          constructor <;> linarith
        rw [Finset.sum_range_succ]
        linarith
      · have hk : k = m + 1 := by omega
        rw [hk]
        have hs0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), |pos j - pos (j + 1)| :=
          Finset.sum_nonneg (fun j _ => abs_nonneg _)
        simp only [sub_self, abs_zero]
        exact hs0

lemma K_piecewise_sum {i₀ m : ℕ} (hi : i₀ ∈ Finset.range m)
    {D : ℕ → ℝ} {Dcut : ℝ} (hD0 : ∀ j, 0 ≤ D j) (hDcut0 : 0 ≤ Dcut) :
    (∀ j, 0 ≤ (if j = i₀ then Dcut else D j)) ∧
      (∑ j ∈ Finset.range m, (if j = i₀ then Dcut else D j)) =
        Dcut + ∑ j ∈ (Finset.range m).erase i₀, D j := by
  have hK0 : ∀ j, 0 ≤ (if j = i₀ then Dcut else D j) := by
    intro j
    by_cases hj : j = i₀
    · rw [ite_eq_left hj]
      exact hDcut0
    · rw [ite_eq_right hj]
      exact hD0 j
  refine ⟨hK0, ?_⟩
  have hsum_split := (Finset.add_sum_erase (Finset.range m)
    (fun j => if j = i₀ then Dcut else D j) hi).symm
  have hKi : (if i₀ = i₀ then Dcut else D i₀) = Dcut :=
    ite_eq_left (rfl : i₀ = i₀)
  rw [hKi] at hsum_split
  have htail : (∑ j ∈ (Finset.range m).erase i₀, if j = i₀ then Dcut else D j) =
      ∑ j ∈ (Finset.range m).erase i₀, D j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hmem := Finset.mem_erase.mp hj
    exact ite_eq_right hmem.1
  rw [htail] at hsum_split
  exact hsum_split

lemma sum_piece_K_ineq {U Z K : ℕ → ℝ} {c : ℝ} {m : ℕ}
    (_hc : 0 < c) (h : ∀ j, j < m → U j + c * K j ≤ Z j) :
    (∑ j ∈ Finset.range m, U j) + c * (∑ j ∈ Finset.range m, K j) ≤
      ∑ j ∈ Finset.range m, Z j := by
  have hs := Finset.sum_le_sum (s := Finset.range m)
    (f := fun j => U j + c * K j) (g := Z) (fun j hj => h j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact hs

lemma bins_pointwise_real {Uf SU R u β τ c θ K PS SZ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) (_hc : 0 < c) (hθ : 0 < θ)
    (hK0 : 0 ≤ K) (hPS0 : 0 ≤ PS)
    (hu : u = Uf + τ * R) (hUf : Uf = β * SU)
    (hR : R ≤ β ^ 2 * (PS + K))
    (htau : τ * β ≤ c / 2)
    (hsum : SU + c * PS ≤ SZ) :
    (θ / β) * u ≤ θ * SZ - (θ * c / 2) * PS + (θ * c / 2) * K := by
  have hτR := mul_le_mul_of_nonneg_left hR hτ.le
  have hPSK0 : 0 ≤ PS + K := by linarith
  have hβPSK0 : 0 ≤ β * (PS + K) := mul_nonneg hβ.le hPSK0
  have htau' := mul_le_mul_of_nonneg_right htau hβPSK0
  have hsum' := mul_le_mul_of_nonneg_left hsum hβ.le
  have hmulQ := mul_le_mul_of_nonneg_left
    (show u ≤ β * SZ - (β * c / 2) * PS + (β * c / 2) * K by linarith)
    (div_nonneg hθ.le hβ.le)
  have hreq : (θ / β) * (β * SZ - (β * c / 2) * PS + (β * c / 2) * K) =
      θ * SZ - (θ * c / 2) * PS + (θ * c / 2) * K := by
    field_simp [ne_of_gt hβ]
  rw [hreq] at hmulQ
  exact hmulQ

lemma bins_exponent_sum_le {m : ℕ} {Uf R u β τ c θ K : ℝ} {Z U P : ℕ → ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c) (hθ : 0 < θ)
    (hK0 : 0 ≤ K) (hPS0 : 0 ≤ ∑ j ∈ Finset.range m, P j)
    (hu : u = Uf + τ * R) (hUf : Uf = β * (∑ j ∈ Finset.range m, U j))
    (hR : R ≤ β ^ 2 * ((∑ j ∈ Finset.range m, P j) + K))
    (htau : τ * β ≤ c / 2)
    (hsum : (∑ j ∈ Finset.range m, U j) + c * (∑ j ∈ Finset.range m, P j) ≤
      ∑ j ∈ Finset.range m, Z j) :
    (θ / β) * u ≤
      ∑ j ∈ Finset.range m, (θ * Z j - (θ * c / 2) * P j) + (θ * c / 2) * K := by
  have hraw := bins_pointwise_real hβ hτ hc hθ hK0 hPS0 hu hUf hR htau hsum
  have hsum_eq : (∑ j ∈ Finset.range m, (θ * Z j - (θ * c / 2) * P j)) =
      θ * (∑ j ∈ Finset.range m, Z j) -
        (θ * c / 2) * (∑ j ∈ Finset.range m, P j) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  exact hraw

end PhysicalModulus

end TetrominoDeposition.Cell
