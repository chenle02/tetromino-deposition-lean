/-
Le Chen. B09 chain factor lintegral product bound with reversed piece windows and pure
exponent algebra with separate path and label penalty sums.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusPerFactor
public import TetrominoDeposition.Cell.PhysicalModulusChainTsum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

lemma bins_exponent_sum_le2 {m : ℕ} {Uf R u β τ c θ K : ℝ} {Z U P Q : ℕ → ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c) (hθ : 0 < θ)
    (hK0 : 0 ≤ K) (hPS0 : 0 ≤ ∑ j ∈ Finset.range m, P j)
    (hu : u = Uf + τ * R) (hUf : Uf = β * (∑ j ∈ Finset.range m, U j))
    (hR : R ≤ β ^ 2 * ((∑ j ∈ Finset.range m, P j) + K))
    (htau : τ * β ≤ c / 2)
    (hsum : (∑ j ∈ Finset.range m, U j) + c * (∑ j ∈ Finset.range m, P j) ≤
      ∑ j ∈ Finset.range m, Z j)
    (hQP : (∑ j ∈ Finset.range m, Q j) ≤ (∑ j ∈ Finset.range m, P j)) :
    (θ / β) * u ≤
      ∑ j ∈ Finset.range m, (θ * Z j - (θ * c / 2) * Q j) + (θ * c / 2) * K := by
  have hraw := bins_exponent_sum_le hβ hτ hc hθ hK0 hPS0 hu hUf hR htau hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hraw
  have hcQ : (θ * c / 2) * (∑ j ∈ Finset.range m, Q j) ≤
      (θ * c / 2) * (∑ j ∈ Finset.range m, P j) :=
    mul_le_mul_of_nonneg_left hQP (by positivity)
  have hsum_eq : (∑ j ∈ Finset.range m, (θ * Z j - (θ * c / 2) * Q j)) =
      θ * (∑ j ∈ Finset.range m, Z j) -
        (θ * c / 2) * (∑ j ∈ Finset.range m, Q j) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  linarith

lemma lintegral_rev_chain_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {Bm : Ω → Bits}
    (hM : MarkedClocks α P N Bm)
    (g : ℕ → ℤ → ℤ → Counts × Marks → ℝ≥0∞)
    (hg : ∀ p a b, Measurable (g p a b))
    (ts : ℕ → Time) (d : Time) (hts : Monotone ts)
    (hts_add : ∀ j, ts j + d = ts (j + 1))
    (Mbd : ℤ → ℤ → ℝ≥0∞) (A B : ℕ → ℤ) :
    ∀ (m : ℕ),
      (∀ p a b, (∫⁻ ω, g p a b
        (modSlab (N ω) (marks (Bm ω)) (ts p) (ts (p + 1))) ∂P) ≤ Mbd a b) →
      (∫⁻ ω, (∏ j ∈ Finset.range m,
        g (m - 1 - j) (A j) (B j)
          (modSlab (N ω) (marks (Bm ω)) (ts (m - 1 - j))
            (ts (m - 1 - j + 1)))) ∂P) ≤
        ∏ j ∈ Finset.range m, Mbd (A j) (B j) := by
  intro m hg_l
  set g' : ℕ → Counts × Marks → ℝ≥0∞ :=
    fun p r => g p (A (m - 1 - p)) (B (m - 1 - p)) r with hg'def
  have hg'meas : ∀ p, Measurable (g' p) := fun p => hg p _ _
  have hprod_eq : ∀ ω : Ω,
      (∏ j ∈ Finset.range m,
        g (m - 1 - j) (A j) (B j)
          (modSlab (N ω) (marks (Bm ω)) (ts (m - 1 - j))
            (ts (m - 1 - j + 1)))) =
      (∏ p ∈ Finset.range m,
        g' p (modSlab (N ω) (marks (Bm ω)) (ts p) (ts (p + 1)))) := by
    intro ω
    rw [← Finset.prod_range_reflect (fun j =>
      g (m - 1 - j) (A j) (B j)
        (modSlab (N ω) (marks (Bm ω)) (ts (m - 1 - j))
          (ts (m - 1 - j + 1)))) m]
    apply Finset.prod_congr rfl
    intro p hp
    have hpm : p < m := Finset.mem_range.mp hp
    have hidx : m - 1 - (m - 1 - p) = p := by omega
    simp only [g']
    rw [hidx]
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hprod_eq),
    lintegral_prod_slabs_eq hM g' hg'meas ts d hts hts_add m]
  have hprod_le : (∏ p ∈ Finset.range m, ∫⁻ ω,
      g' p (modSlab (N ω) (marks (Bm ω)) (ts p) (ts (p + 1))) ∂P) ≤
      ∏ p ∈ Finset.range m, Mbd (A (m - 1 - p)) (B (m - 1 - p)) := by
    apply Finset.prod_le_prod
    intro p hp
    have hgp := hg_l p (A (m - 1 - p)) (B (m - 1 - p))
    simpa only [hg'def] using hgp
  refine le_trans hprod_le ?_
  exact le_of_eq (Finset.prod_range_reflect (fun j => Mbd (A j) (B j)) m)

end PhysicalModulus

end TetrominoDeposition.Cell
