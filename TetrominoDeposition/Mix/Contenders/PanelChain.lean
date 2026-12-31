/-
Le Chen. A part of L:mix-diameter: the sum over the sequences of bins of
consecutive panels, forward in time from a known first bin, and the reading of one panel as a
path with ordinary ends. `Mix/PathCost/Chain` does the same backward in time. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.PathCost.Bins
public import TetrominoDeposition.Mix.PathCost.Cuts
public import TetrominoDeposition.Mix.ContenderTarget
import TetrominoDeposition.Cell.PhysicalModulusRevProd
import TetrominoDeposition.Exchange.PriceTable.TimePassage
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.Contenders

open Ages Graphical Cell PathMotion PathCost
open Ages (Diagram)
open Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The weight of a sequence of bins that starts in the bin k at the age e. The panel j starts at
the age e + j r. -/
def panelsWeight (X : Diagram S) (g : ℤ → ℤ → Counts × Marks → ℝ≥0∞) (e r : ℝ) (m : ℕ) (k : ℤ)
    (v : Fin m → ℤ) (ω : S) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range m, g (pseq k v j) (vfun v j) (pieceRecord X (e + (j:ℝ) * r) r ω)

lemma panelsWeight_meas {g : ℤ → ℤ → Counts × Marks → ℝ≥0∞} (hg : ∀ a b, Measurable (g a b))
    (e r : ℝ) (m : ℕ) (k : ℤ) (v : Fin m → ℤ) : Measurable (panelsWeight X g e r m k v) :=
  Finset.measurable_prod _ fun _ _ => (hg _ _).comp (pieceRecord_meas _ _)

/-- The mean of the sum of all weights is at most J ^ m. -/
theorem panels_moment {g : ℤ → ℤ → Counts × Marks → ℝ≥0∞} (hg : ∀ a b, Measurable (g a b))
    {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) {G : ℤ → ℤ → ℝ≥0∞} {J : ℝ≥0∞}
    (hG : ∀ e', 0 ≤ e' → ∀ a b, ∫⁻ ω, g a b (pieceRecord X e' r ω) ∂X.law ≤ G a b)
    (hJ : ∀ a, ∑' b, G a b ≤ J) (m : ℕ) (k : ℤ) :
    ∫⁻ ω, ∑' v, panelsWeight X g e r m k v ω ∂X.law ≤ J ^ m := by
  rw [lintegral_tsum fun v => (panelsWeight_meas hg e r m k v).aemeasurable]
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
    (fun j => pseq k v (m-1-j)) (fun j => vfun v (m-1-j)) m fun p a b => by
      rw [← hs p]
      exact hG (e + (p:ℝ) * r) (add_nonneg he (mul_nonneg p.cast_nonneg hr)) a b
  rw [Finset.prod_range_reflect (fun j => G (pseq k v j) (vfun v j)) m] at h
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  rw [panelsWeight, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hs]
  rfl

/-- One sequence of bins is one term of the sum. -/
lemma le_panels (g : ℤ → ℤ → Counts × Marks → ℝ≥0∞) (e r : ℝ) (m : ℕ) (s : ℕ → ℤ) (ω : S) :
    ∏ j ∈ Finset.range m, g (s j) (s (j+1)) (pieceRecord X (e + (j:ℝ) * r) r ω) ≤
      ∑' v, panelsWeight X g e r m (s 0) v ω := by
  refine le_trans (le_of_eq ?_) (le_tsum (fun v => panelsWeight X g e r m (s 0) v ω)
    fun i : Fin m => s (i+1))
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 (i : ℕ) (hi : i < m) : vfun (fun i : Fin m => s (i+1)) i = s (i+1) := vfun_lt _ hi
  have hj := Finset.mem_range.1 hj
  rw [h1 j hj]
  cases j with
  | zero => rfl
  | succ j => rw [pseq_succ, h1 j (by omega)]

/-- Markov's inequality for the sum over the sequences from a finite set of first bins. -/
theorem panels_tail {g : ℤ → ℤ → Counts × Marks → ℝ≥0∞} (hg : ∀ a b, Measurable (g a b))
    {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) {G : ℤ → ℤ → ℝ≥0∞} {J : ℝ} (hJ₀ : 0 ≤ J)
    (hG : ∀ e', 0 ≤ e' → ∀ a b, ∫⁻ ω, g a b (pieceRecord X e' r ω) ∂X.law ≤ G a b)
    (hJ : ∀ a, ∑' b, G a b ≤ ENNReal.ofReal J) (m : ℕ) (F : Finset ℤ) (z : ℝ) :
    X.law.real {ω | ∃ k ∈ F, ENNReal.ofReal (Real.exp z) ≤ ∑' v, panelsWeight X g e r m k v ω} ≤
      F.card * (J ^ m * Real.exp (-z)) := by
  have h1 (k : ℤ) : X.law.real {ω | ENNReal.ofReal (Real.exp z) ≤
      ∑' v, panelsWeight X g e r m k v ω} ≤ J ^ m * Real.exp (-z) := by
    have hm : Measurable fun ω => ∑' v, panelsWeight X g e r m k v ω :=
      Measurable.tsum fun v => panelsWeight_meas hg e r m k v
    have h := meas_ge_le_lintegral_div (μ := X.law) hm.aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos z)).ne' ENNReal.ofReal_ne_top
    have h' := h.trans (ENNReal.div_le_div_right (panels_moment hg he hr hG hJ m k) _)
    rw [← ENNReal.ofReal_pow hJ₀, ← ENNReal.ofReal_div_of_pos (Real.exp_pos z)] at h'
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h'
  have h2 : {ω | ∃ k ∈ F, ENNReal.ofReal (Real.exp z) ≤ ∑' v, panelsWeight X g e r m k v ω} =
      ⋃ k ∈ F, {ω | ENNReal.ofReal (Real.exp z) ≤ ∑' v, panelsWeight X g e r m k v ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h2]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- When no launch falls on the two ends of the panel, the choice of the layers does not matter. -/
lemma piece_runs {ω : S} {a f : ℝ} (ha : ∀ i, ¬ ring (X.N ω) i (X.physical a))
    (hf : ∀ i, ¬ ring (X.N ω) i (X.physical f)) {w : Set Time} (hw : Between X a f w)
    {x y q : ℤ} {V : Set ℤ} (h : pieceOn X a w x y q V ω) : ∃ l, runs X ω a f l y x q := by
  obtain ⟨z, r, p, U, W, ⟨cs, h1, -⟩, h2, rfl, -⟩ := h
  have none : ∀ u ∈ w ∩ {X.physical a}, ¬ ring (X.N ω) z u := fun u hu hr => by
    obtain rfl := mem_singleton_iff.1 hu.2
    exact ha z hr
  obtain ⟨rfl, rfl, -⟩ := (Ring.Confined.route_empty none).1 h2
  refine ⟨cs, ?_⟩
  rw [add_zero]
  refine (Exchange.PriceTable.route_window_congr (s := X.physical a) (s' := X.physical a)
    (fun v ⟨i, hv⟩ => ⟨Iff.rfl, ?_⟩)).1 h1
  constructor
  · exact fun hu => ⟨hu.2, (hw.2 hu.1).2⟩
  · exact fun hu => ⟨hw.1 ⟨hu.1, hu.2.lt_of_ne fun e => hf i (e ▸ hv)⟩, hu.1⟩

end TetrominoDeposition.Mix.Contenders
