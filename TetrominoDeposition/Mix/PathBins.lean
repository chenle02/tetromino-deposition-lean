/-
Le Chen. Proof: a long path cut into m pieces of one length. Each piece
has one variable per bin of starts. The sum over all sequences of bins has a mean of at most a
constant to the power m, and it bounds the exponential of the value of every path from the
origin. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Cell.PhysicalModulusRevProd
public import TetrominoDeposition.Cell.PhysicalModulusGridRoutes
import TetrominoDeposition.Cell.PhysicalModulusCutLocate
import TetrominoDeposition.Ages.SlabCut
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.PathBins

open Graphical Cell Cell.PhysicalModulus
open Ages (Diagram)

/-- The share of one piece p in the sum: its variable at the bin a of its start, and the price of
the change from a to the bin b of its end. -/
def factor (G : ℕ → ℤ → Counts × Marks → ℝ) (θ κ : ℝ) (p : ℕ) (a b : ℤ)
    (r : Counts × Marks) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ * G p a r)) * gapW κ a b

/-- The sum over all sequences of bins. The last piece m - 1 is read first, from the bin k. -/
def binWeight (G : ℕ → ℤ → Counts × Marks → ℝ) (θ κ : ℝ) (R : ℕ → Counts × Marks)
    (m : ℕ) (k : ℤ) : ℝ≥0∞ :=
  ∑' v : Fin m → ℤ, ∏ j ∈ Finset.range m,
    factor G θ κ (m - 1 - j) (pseq k v j) (vfun v j) (R (m - 1 - j))

variable {G : ℕ → ℤ → Counts × Marks → ℝ} {θ κ : ℝ}

lemma factor_meas (hG : ∀ p k, Measurable (G p k)) (p : ℕ) (a b : ℤ) :
    Measurable (factor G θ κ p a b) :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hG p a).const_mul θ))).mul_const _

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The records of the pieces between the ages ts p. -/
def pieces (N : Ω → Counts) (M : Ω → Bits) (ts : ℕ → Time) (ω : Ω) (p : ℕ) : Counts × Marks :=
  modSlab (N ω) (marks (M ω)) (ts p) (ts (p + 1))

omit [IsProbabilityMeasure P] in
lemma pieces_meas (hM : MarkedClocks α P N M) (ts : ℕ → Time) (p : ℕ) :
    Measurable fun ω => pieces N M ts ω p :=
  (measurable_modSlab_pair _ _).comp (hM.1.1.prodMk (marks_meas.comp hM.2.1))

omit [IsProbabilityMeasure P] in
lemma prod_meas (hM : MarkedClocks α P N M) (hG : ∀ p k, Measurable (G p k)) (ts : ℕ → Time)
    (m : ℕ) (k : ℤ) (v : Fin m → ℤ) : Measurable fun ω => ∏ j ∈ Finset.range m,
      factor G θ κ (m - 1 - j) (pseq k v j) (vfun v j) (pieces N M ts ω (m - 1 - j)) :=
  Finset.measurable_prod _ fun _ _ => (factor_meas hG _ _ _).comp (pieces_meas hM ts _)

omit [IsProbabilityMeasure P] in
lemma binWeight_meas (hM : MarkedClocks α P N M) (hG : ∀ p k, Measurable (G p k))
    (ts : ℕ → Time) (m : ℕ) (k : ℤ) :
    Measurable fun ω => binWeight G θ κ (pieces N M ts ω) m k :=
  Measurable.tsum fun v => prod_meas hM hG ts m k v

/-- The pieces are independent, so each sequence of bins has the product of the means. -/
theorem binWeight_mean (hM : MarkedClocks α P N M) (hG : ∀ p k, Measurable (G p k))
    {ts : ℕ → Time} {d : Time} (hts : Monotone ts) (hd : ∀ j, ts j + d = ts (j + 1))
    (hκ : 0 < κ) {K : ℝ}
    (hK : ∀ p k, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * G p k (pieces N M ts ω p))) ∂P ≤
      ENNReal.ofReal K) (m : ℕ) (k : ℤ) :
    ∫⁻ ω, binWeight G θ κ (pieces N M ts ω) m k ∂P ≤ ENNReal.ofReal (K * rowGapB κ) ^ m := by
  let f : ℕ → ℤ → ℤ → ℝ≥0∞ := fun _ a b => ENNReal.ofReal K * gapW κ a b
  have h₁ (p : ℕ) (a b : ℤ) : ∫⁻ ω, factor G θ κ p a b
      (modSlab (N ω) (marks (M ω)) (ts p) (ts (p + 1))) ∂P ≤ ENNReal.ofReal K * gapW κ a b := by
    have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * G p a (pieces N M ts ω p))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((hG p a).comp (pieces_meas hM ts p)).const_mul θ))
    exact (lintegral_mul_const (gapW κ a b) hm).trans_le (mul_le_mul_left (hK p a) _)
  have h₂ (v : Fin m → ℤ) : ∫⁻ ω, (∏ j ∈ Finset.range m, factor G θ κ (m - 1 - j) (pseq k v j)
      (vfun v j) (pieces N M ts ω (m - 1 - j))) ∂P ≤ cprod f m k v := by
    rw [cprod_bridge]
    exact lintegral_rev_chain_prod hM (factor G θ κ) (factor_meas hG) ts d hts hd
      (fun a b => ENNReal.ofReal K * gapW κ a b) (pseq k v) (vfun v) m h₁
  unfold binWeight
  rw [lintegral_tsum fun v => (prod_meas hM hG ts m k v).aemeasurable]
  refine (tsum_le_tsum h₂).trans (chainT_le m f _ (fun _ a => ?_) k)
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul' (rowGapB_pos hκ).le]
  exact mul_le_mul_right (row_sum_le κ hκ a) _

end Mean

/-- The sequence of bins L m, ..., L 0 of one path is among those of the sum. -/
theorem le_binWeight (R : ℕ → Counts × Marks) (m : ℕ) (L : ℕ → ℤ) :
    ENNReal.ofReal (Real.exp (∑ p ∈ Finset.range m,
      (θ * G p (L (p + 1)) (R p) - κ * gapVal (L (p + 1)) (L p)))) ≤
        binWeight G θ κ R m (L m) := by
  let v : Fin m → ℤ := fun j => L (m - 1 - j)
  have hv (j : ℕ) (hj : j < m) : vfun v j = L (m - 1 - j) := vfun_lt v hj
  have hs (j : ℕ) (hj : j < m) : pseq (L m) v j = L (m - 1 - j + 1) := by
    cases j with
    | zero => rw [pseq_zero, show m - 1 - 0 + 1 = m by omega]
    | succ i => rw [pseq_succ, hv i (by omega), show m - 1 - i = m - 1 - (i + 1) + 1 by omega]
  refine le_trans (le_of_eq ?_) (le_tsum _ v)
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [hv j hj', hs j hj', factor, gapW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

section Path

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The part of E:mix-41 that is used here: at the age r and the scale a one variable per interval
and centre bounds V with a price c for the displacement, and it has an exponential tail. -/
def PieceBound (r a c F σ : ℝ) : Prop :=
  ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
    (∀ h : ℝ, 0 ≤ h → X.law.real {ω | h < G (slabRecord X e r ω)} ≤ F * Real.exp (-(σ * h))) ∧
    ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e r ω cs x y q → |(y:ℝ) - z| ≤ a ^ 2 →
      pathValue X r a q + c * (|(x:ℝ) - y| / a ^ 2) ≤ G (slabRecord X e r ω)

lemma physical_mono : Monotone X.physical := fun _ _ h =>
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

/-- E:mix-41 at the start of the interval, where the site is the end of the path. -/
theorem piece_bound {a₀ c F σ r a : ℝ} (hr : 0 ≤ r)
    (h : ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
      let Z := fun ω => G (slabRecord X e r ω)
      (∀ ω, 0 ≤ Z ω) ∧
      (∀ h : ℝ, 0 ≤ h → X.law.real {ω | h < Z ω} ≤ F * Real.exp (-(σ * h))) ∧
      ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e r ω cs x y q →
        |(y:ℝ) - z| ≤ a ^ 2 →
        (∀ l ∈ Icc 0 r, ∀ (b : Bool) (p : ℤ), siteOn X e r ω cs x y q l b p →
          pathValue X r a q + c * (|(p:ℝ) - y| / a ^ 2) ≤ Z ω) ∧
        ∀ l l' : ℝ, 0 ≤ l → l ≤ l' → l' ≤ r → ∀ (b b' : Bool) (p p' : ℤ),
          siteOn X e r ω cs x y q l b p → siteOn X e r ω cs x y q l' b' p' →
            pathValue X r a q +
              c * (|(p':ℝ) - p| / (a ^ 2 * ((l' - l + 1) / r) ^ a₀)) ≤ Z ω) :
    PieceBound X r a c F σ := by
  intro e z he
  obtain ⟨G, hG, -, ht, hp⟩ := h e z he
  refine ⟨G, hG, ht, ?_⟩
  filter_upwards [hp] with ω hω cs x y q hq hy
  refine (hω cs x y q hq hy).1 r ⟨hr, le_rfl⟩ false x ?_
  unfold siteOn
  rw [add_sub_cancel_right]
  exact modCutPos_left_of_route (physical_mono X (le_add_of_nonneg_right hr)) hq

lemma gridT_physical {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    gridT 0 (X.physical r) p = X.physical (p * r) := by
  apply NNReal.coe_injective
  simp only [gridT, Diagram.physical, zero_add, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (div_nonneg hr X.pos.le),
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg p) hr) X.pos.le)]
  ring

lemma value_sum (r a : ℝ) (k : ℕ → ℤ) (m : ℕ) :
    pathValue X (m * r) a (∑ p ∈ Finset.range m, k p) =
      ∑ p ∈ Finset.range m, pathValue X r a (k p) := by
  simp only [pathValue, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Int.cast_sum, Finset.mul_sum]
  ring

/-- The growth factor per piece. It depends on the constants of E:mix-41 only. -/
def growth (c F σ : ℝ) : ℝ := expMomentBound F σ (σ/2) * rowGapB (σ/2 * (c/2))

/-- One variable of mean at most growth^m bounds the exponential of the value of every path of m
pieces from the origin, with half of the price per displacement. -/
theorem path_bins {r a c F σ : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ)
    (h : PieceBound X r a c F σ) (m : ℕ) :
    ∃ W : S → ℝ≥0∞, Measurable W ∧ ∫⁻ ω, W ω ∂X.law ≤ ENNReal.ofReal (growth c F σ) ^ m ∧
      ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x q : ℤ), pathOn X 0 (m * r) ω cs x 0 q →
        ENNReal.ofReal (Real.exp (σ/2 *
          (pathValue X (m * r) a q + c/2 * (|(x:ℝ)| / a ^ 2)))) ≤ W ω := by
  have := X.prob
  have hw : 0 < a ^ 2 := by positivity
  have hκ : 0 < σ/2 * (c/2) := by positivity
  choose G hG hT hB using fun (p : ℕ) (k : ℤ) =>
    h (p * r) (zLab 0 (a ^ 2) k) (mul_nonneg (Nat.cast_nonneg p) hr)
  let ts := gridT 0 (X.physical r)
  have hrec (p : ℕ) (ω : S) : pieces X.N X.B ts ω p = slabRecord X (p * r) r ω := by
    simp only [pieces, slabRecord, ts, gridT_physical X hr]
    rw [show ((p + 1 : ℕ) : ℝ) * r = p * r + r by push_cast; ring]
  refine ⟨fun ω => binWeight G (σ/2) (σ/2 * (c/2)) (pieces X.N X.B ts ω) m 0,
    binWeight_meas X.clocks hG ts m 0,
    binWeight_mean X.clocks hG (gridT_mono _ _) (gridT_succ _ _) hκ (fun p k => ?_) m 0, ?_⟩
  · refine tail_exp_moment ((hG p k).comp (pieces_meas X.clocks ts p)) hF hσ (half_pos hσ)
      (half_lt_self hσ) fun z hz => ?_
    have hs : {ω | z < G p k (pieces X.N X.B ts ω p)} =
        {ω | z < G p k (slabRecord X (p * r) r ω)} := by simp only [hrec]
    exact (congrArg X.law.real hs).trans_le (hT p k z (zero_le_one.trans hz))
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (hB p)] with ω hω cs x q hq
  have hD : ((X.physical (m * r) : Time) : ℝ) = (m:ℝ) * (X.physical r : ℝ) := by
    rw [← gridT_physical X hr]
    simp [gridT]
  have hq' : Route (X.N ω) (marks (X.B ω)) 0 0 (Ioc 0 (0 + X.physical (m * r))) cs x q := by
    have h₀ : X.physical 0 = 0 := by simp [Diagram.physical]
    unfold pathOn at hq
    rw [h₀, zero_add] at hq
    rwa [zero_add]
  obtain ⟨w, k, hw₀, hwm, hR, hk, -, -⟩ := grid_route_decomp hD hq'
  let L : ℕ → ℤ := fun p => binLabel 0 (a ^ 2) (w p)
  have hL : L m = 0 := by simp [L, hwm, binLabel]
  let D : ℕ → ℝ := fun p => |(w p : ℝ) - w (p + 1)| / a ^ 2
  have hp (p : ℕ) (hpm : p < m) : pathValue X r a (k p) + c * D p ≤
      G p (L (p + 1)) (pieces X.N X.B ts ω p) := by
    obtain ⟨l, hl⟩ := hR p hpm
    rw [hrec]
    refine hω p (L (p + 1)) l (w p) (w (p + 1)) (k p) ?_ (binLabel_abs_le hw)
    unfold pathOn
    rw [gridT_physical X hr, gridT_physical X hr,
      show ((p + 1 : ℕ) : ℝ) * r = p * r + r by push_cast; ring] at hl
    exact hl
  have hg (p : ℕ) : gapVal (L (p + 1)) (L p) ≤ D p := by
    have h₁ := binLabel_spec (z := 0) (y_pos := (w (p + 1) : ℝ)) hw
    have h₂ := binLabel_spec (z := 0) (y_pos := (w p : ℝ)) hw
    refine (gapVal_le_of_offsets hw h₁.1 h₁.2 h₂.1 h₂.2).trans_eq ?_
    rw [abs_sub_comm]
  have hx : |(x:ℝ)| / a ^ 2 ≤ ∑ p ∈ Finset.range m, D p := by
    have := abs_sub_le_range_sum (fun p => (w p : ℝ)) 0 m (Nat.zero_le m)
    rw [hw₀, hwm, Int.cast_zero, sub_zero] at this
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right this hw.le
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    ((le_binWeight (pieces X.N X.B ts ω) m L).trans_eq (by rw [hL]))
  rw [← hk, value_sum]
  calc _ ≤ σ/2 * (∑ p ∈ Finset.range m, pathValue X r a (k p) +
        c/2 * ∑ p ∈ Finset.range m, D p) := by gcongr
    _ = ∑ p ∈ Finset.range m, σ/2 * (pathValue X r a (k p) + c/2 * D p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun p hpm => ?_
  have h₁ := mul_le_mul_of_nonneg_left (hp p (Finset.mem_range.1 hpm)) (half_pos hσ).le
  have h₂ := mul_le_mul_of_nonneg_left (hg p) hκ.le
  linarith

end Path

end TetrominoDeposition.Mix.PathBins
