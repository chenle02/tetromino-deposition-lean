/-
Le Chen. L:mix-a33: the sum over all sequences of bins on m equal pieces.
The weight of a pair of bins on a piece is any measurable function of the clocks of this
piece. Its mean may depend on the pair, with a common bound J for the sum over the second bin.
-/
module

public import TetrominoDeposition.Mix.PathCost.Worst
public import TetrominoDeposition.Cell.PhysicalModulusChainTsum
import TetrominoDeposition.Cell.PhysicalModulusRevProd
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell Endgame PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The weight of a sequence of bins that starts in the bin k. The piece j is the one that ends at
the age e + (m - j) r, so the sequence runs backward in time, as the paths do. -/
def chainWeight (X : Diagram S) (g : ℤ → ℤ → Counts × Marks → ℝ≥0∞) (e r : ℝ) (m : ℕ) (k : ℤ)
    (v : Fin m → ℤ) (ω : S) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range m, g (pseq k v j) (vfun v j) (pieceRecord X (e + ((m-1-j : ℕ):ℝ) * r) r ω)

lemma pieceRecord_meas (e r : ℝ) : Measurable (pieceRecord X e r) :=
  (measurable_modSlab_pair _ _).comp
    (X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1))

/-- The mean of the sum of all weights is at most J ^ m. -/
theorem chain_moment {g : ℤ → ℤ → Counts × Marks → ℝ≥0∞} (hg : ∀ a b, Measurable (g a b))
    {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) {G : ℤ → ℤ → ℝ≥0∞} {J : ℝ≥0∞}
    (hG : ∀ e', 0 ≤ e' → ∀ a b, ∫⁻ ω, g a b (pieceRecord X e' r ω) ∂X.law ≤ G a b)
    (hJ : ∀ a, ∑' b, G a b ≤ J) (m : ℕ) (k : ℤ) :
    ∫⁻ ω, ∑' v, chainWeight X g e r m k v ω ∂X.law ≤ J ^ m := by
  have hm (v : Fin m → ℤ) : Measurable (chainWeight X g e r m k v) :=
    Finset.measurable_prod _ fun j _ => (hg _ _).comp (pieceRecord_meas _ _)
  rw [lintegral_tsum fun v => (hm v).aemeasurable]
  refine le_trans (tsum_le_tsum fun v => ?_) (chainT_le m (fun _ => G) J (fun _ => hJ) k)
  rw [cprod_bridge]
  let ts : ℕ → Time := fun j => X.physical (e + (j:ℝ) * r)
  have hs (j : ℕ) : ts j + X.physical r = ts (j+1) := by
    simp only [ts]
    rw [← X.physical_add (add_nonneg he (mul_nonneg j.cast_nonneg hr)) hr]
    congr 1
    push_cast
    ring
  have hts : Monotone ts := monotone_nat_of_le_succ fun j => by
    rw [← hs j]
    exact le_self_add
  have h := lintegral_rev_chain_prod X.clocks (fun _ => g) (fun _ => hg) ts (X.physical r) hts hs G
    (pseq k v) (vfun v) m fun p a b => by
      rw [← hs p]
      exact hG (e + (p:ℝ) * r) (add_nonneg he (mul_nonneg p.cast_nonneg hr)) a b
  simp only [← hs] at h
  exact h

/-- One sequence of bins is one term of the sum. -/
lemma le_chain (g : ℤ → ℤ → Counts × Marks → ℝ≥0∞) (e r : ℝ) (m : ℕ) (s : ℕ → ℤ) (ω : S) :
    ∏ j ∈ Finset.range m, g (s j) (s (j+1)) (pieceRecord X (e + ((m-1-j : ℕ):ℝ) * r) r ω) ≤
      ∑' v, chainWeight X g e r m (s 0) v ω := by
  refine le_trans (le_of_eq ?_) (le_tsum (fun v => chainWeight X g e r m (s 0) v ω)
    fun i : Fin m => s (i+1))
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 (i : ℕ) (hi : i < m) : vfun (fun i : Fin m => s (i+1)) i = s (i+1) := vfun_lt _ hi
  have hj := Finset.mem_range.1 hj
  rw [h1 j hj]
  cases j with
  | zero => rfl
  | succ j => rw [pseq_succ, h1 j (by omega)]

/-- Markov's inequality for the sum over the sequences from a finite set of first bins. -/
theorem chain_tail {g : ℤ → ℤ → Counts × Marks → ℝ≥0∞} (hg : ∀ a b, Measurable (g a b))
    {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) {G : ℤ → ℤ → ℝ≥0∞} {J : ℝ} (hJ₀ : 0 ≤ J)
    (hG : ∀ e', 0 ≤ e' → ∀ a b, ∫⁻ ω, g a b (pieceRecord X e' r ω) ∂X.law ≤ G a b)
    (hJ : ∀ a, ∑' b, G a b ≤ ENNReal.ofReal J) (m : ℕ) (F : Finset ℤ) (z : ℝ) :
    X.law.real {ω | ∃ k ∈ F, ENNReal.ofReal (Real.exp z) ≤ ∑' v, chainWeight X g e r m k v ω} ≤
      F.card * (J ^ m * Real.exp (-z)) := by
  have h1 (k : ℤ) : X.law.real {ω | ENNReal.ofReal (Real.exp z) ≤
      ∑' v, chainWeight X g e r m k v ω} ≤ J ^ m * Real.exp (-z) := by
    have hm : Measurable fun ω => ∑' v, chainWeight X g e r m k v ω :=
      Measurable.tsum fun v =>
        Finset.measurable_prod _ fun j _ => (hg _ _).comp (pieceRecord_meas _ _)
    have h := meas_ge_le_lintegral_div (μ := X.law) hm.aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos z)).ne' ENNReal.ofReal_ne_top
    have h' := h.trans (ENNReal.div_le_div_right (chain_moment hg he hr hG hJ m k) _)
    rw [← ENNReal.ofReal_pow hJ₀, ← ENNReal.ofReal_div_of_pos (Real.exp_pos z)] at h'
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h'
  have h2 : {ω | ∃ k ∈ F, ENNReal.ofReal (Real.exp z) ≤ ∑' v, chainWeight X g e r m k v ω} =
      ⋃ k ∈ F, {ω | ENNReal.ofReal (Real.exp z) ≤ ∑' v, chainWeight X g e r m k v ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h2]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

end TetrominoDeposition.Mix.PathCost
