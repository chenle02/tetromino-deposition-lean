/-
Le Chen. L:mix-diameter: on at least half of its panels a path whose
cost is at most m A moves at most D A² and costs at least -D A. The bound D is common to all
fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Contenders.PanelChain
public import TetrominoDeposition.Shells.Diameter.BinAverage

@[expose] public section
noncomputable section

universe v

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.Contenders

open Ages Graphical Cell PathMotion PathCost
open Ages (Diagram)
open Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The weight of a panel from the bin a to the bin b: the positive part of the largest violation
into b, with an eighth of the price of the displacement. -/
def panelWeight (X : Diagram S) (r A θ : ℝ) (hA : 1 ≤ A ^ 2) (a b : ℤ) (R : Counts × Marks) :
    ℝ≥0∞ :=
  (1 + ENNReal.ofReal (Real.exp (θ * worst X r A (bin_le hA b) R))) *
    ENNReal.ofReal (binPrice (θ/8) (a - b))

lemma panelWeight_meas (r A θ : ℝ) (hA : 1 ≤ A ^ 2) (a b : ℤ) :
    Measurable (panelWeight X r A θ hA a b) :=
  ((((worst_meas X r A _).const_mul θ).exp.ennreal_ofReal).const_add 1).mul_const _

/-- The bound for the mean of one panel without the price. -/
def panelMean (c C : ℝ) : ℝ := 1 + max 0 (expMomentBound C c (c/2))

lemma panelMean_pos (c C : ℝ) : 0 < panelMean c C :=
  add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)

lemma panelWeight_mean {r A c C : ℝ} (hr : 0 ≤ r) (hA₀ : 0 < A) (hA : 1 ≤ A ^ 2) (hc : 0 < c)
    (hC : 0 < C) (h : PieceTail X r A c C) {e : ℝ} (he : 0 ≤ e) (a b : ℤ) :
    ∫⁻ ω, panelWeight X r A (c/2) hA a b (pieceRecord X e r ω) ∂X.law ≤
      ENNReal.ofReal (panelMean c C) * ENNReal.ofReal (binPrice (c/2/8) (a - b)) := by
  have hm : Measurable fun ω => worst X r A (bin_le hA b) (pieceRecord X e r ω) :=
    (worst_meas X r A _).comp (pieceRecord_meas e r)
  have := X.prob
  simp only [panelWeight]
  rw [lintegral_mul_const _ ((hm.const_mul _).exp.ennreal_ofReal.const_add 1)]
  refine mul_le_mul_left ?_ _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul, panelMean,
    ENNReal.ofReal_add zero_le_one (le_max_left _ _), ENNReal.ofReal_one]
  refine add_le_add le_rfl ((tail_exp_moment hm hC hc (half_pos hc) (half_lt_self hc)
    fun z hz => ?_).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  refine (worst_tail he hr hA₀ (bin_le hA b) z).trans (h z (by linarith) _ _ (bin_le hA b) ?_)
  linarith [bin_width (W := A ^ 2) b]

/-- The bound for the sum over the next bin. -/
def panelRow (c C : ℝ) : ℝ := max 1 (panelMean c C * binSum (c/2/8))

lemma panelRow_ge (c C : ℝ) : 1 ≤ panelRow c C := le_max_left _ _

/-- The bins that meet the intervals of radius W about the centres in F. -/
def firstBins (W : ℝ) (F : Finset ℝ) : Finset ℤ :=
  F.biUnion fun c => {⌊(c - W) / W⌋, ⌊(c - W) / W⌋ + 1, ⌊c / W⌋, ⌊c / W⌋ + 1}

lemma firstBins_card (W : ℝ) (F : Finset ℝ) : (firstBins W F).card ≤ F.card * 4 :=
  Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_le_four

lemma mem_firstBins {W : ℝ} (hW : 0 < W) {F : Finset ℝ} {c : ℝ} (hc : c ∈ F) {x : ℤ}
    (h : |(x:ℝ) - c| ≤ W) : binOf W x ∈ firstBins W F := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine Finset.mem_biUnion.2 ⟨c, hc, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases le_total (x:ℝ) c with h3 | h3
  · rcases bin_near hW (c := c - W) (y := x) (by linarith) (by linarith) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases bin_near hW (c := c) (y := x) h3 (by linarith) with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- One panel: half of its displacement is at most its cost and the positive part of the largest
violation into the bin of its output. -/
lemma panel_cost {ω : S} (hn : good (X.N ω)) {a r A : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hA₀ : 0 < A)
    (hA : 1 ≤ A ^ 2) {l : List ℤ} {x y q : ℤ} (h : runs X ω a (a+r) l x y q) :
    |(y:ℝ) - x| / A ^ 2 / 2 -
      max 0 (worst X r A (bin_le hA (binOf (A ^ 2) y)) (pieceRecord X a r ω)) ≤
        pathCost X r q / A := by
  have hW : 0 < A ^ 2 := by positivity
  have h1 := gain_le_worst hn ha hr hA₀ (bin_le hA (binOf (A ^ 2) y)) (mem_bin hW y) h
  have h2 := (div_le_iff₀ hA₀).2 h1
  have h3 : (gain X r q + |(x:ℝ) - y| / (2*A)) / A =
      |(y:ℝ) - x| / A ^ 2 / 2 - pathCost X r q / A := by
    rw [abs_sub_comm (x:ℝ) y]
    simp only [gain, pathCost]
    field_simp
    ring
  rw [h3] at h2
  linarith [le_max_right 0 (worst X r A (bin_le hA (binOf (A ^ 2) y)) (pieceRecord X a r ω))]

/-- One panel and its weight. -/
lemma panel_le_weight (X : Diagram S) {r A θ : ℝ} (hA : 1 ≤ A ^ 2) (hθ : 0 ≤ θ) (x y : ℤ)
    (R : Counts × Marks) :
    ENNReal.ofReal (Real.exp (θ * (max 0 (worst X r A (bin_le hA (binOf (A ^ 2) y)) R) -
      |(y:ℝ) - x| / A ^ 2 / 8))) ≤
        panelWeight X r A θ hA (binOf (A ^ 2) x) (binOf (A ^ 2) y) R := by
  have hW : 0 < A ^ 2 := one_pos.trans_le hA
  set V := worst X r A (bin_le hA (binOf (A ^ 2) y)) R with hV
  have h1 : Real.exp (θ * max 0 V) ≤ 1 + Real.exp (θ * V) := by
    rcases max_cases 0 V with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [mul_zero, Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left zero_le_one
  have h2 := bin_dist hW y x
  have h3 : Real.exp (θ * (max 0 V - |(y:ℝ) - x| / A ^ 2 / 8)) ≤
      (1 + Real.exp (θ * V)) * binPrice (θ/8) (binOf (A ^ 2) x - binOf (A ^ 2) y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (binPrice_nonneg _ _))
    rw [binPrice, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ θ/8 by positivity)
    linarith
  refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
    ENNReal.ofReal_one]
  rfl

/-- The bound for one diagram. -/
theorem panels_bound {r A c C : ℝ} (hr : 0 ≤ r) (hA₀ : 0 < A) (hA : 1 ≤ A ^ 2) (hc : 0 < c)
    (hC : 0 < C) (h : PieceTail X r A c C) {e : ℝ} (he : 0 ≤ e) (m : ℕ) (F : Finset ℝ) :
    X.law.real (panelsPay X e r A (2 * (4 * ((1 + Real.log (panelRow c C)) / (c/2)) + 4)) m F)ᶜ ≤
      4 * F.card * Real.exp (-m) := by
  have := X.prob
  set J := panelRow c C with hJ
  have hJ1 : 1 ≤ J := panelRow_ge c C
  set θ := c/2 with hθ
  have hθ0 : 0 < θ := half_pos hc
  set K := (1 + Real.log J) / θ with hK
  have hK0 : 0 < K := div_pos (by linarith [Real.log_nonneg hJ1]) hθ0
  have hη : 0 < θ/8 := by positivity
  have hrow (a : ℤ) : ∑' b, ENNReal.ofReal (panelMean c C) *
      ENNReal.ofReal (binPrice (θ/8) (a - b)) ≤ ENNReal.ofReal J := by
    rw [ENNReal.tsum_mul_left, binPrice_tsum hη, ← ENNReal.ofReal_mul' (binSum_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have tail := panels_tail (X := X) (panelWeight_meas r A θ hA) he hr (zero_le_one.trans hJ1)
    (fun e' he' a b => panelWeight_mean hr hA₀ hA hc hC h he' a b) hrow m
    (firstBins (A ^ 2) F) (θ * (K * m))
  have hexp : J ^ m * Real.exp (-(θ * (K * m))) = Real.exp (-m) := by
    have h1 : J ^ m = Real.exp (m * Real.log J) := by
      rw [Real.exp_natCast_mul, Real.exp_log (one_pos.trans_le hJ1)]
    rw [h1, ← Real.exp_add]
    congr 1
    rw [hK]
    field_simp
    ring
  rw [hexp] at tail
  have hcard : ((firstBins (A ^ 2) F).card : ℝ) ≤ 4 * F.card := by
    have := firstBins_card (A ^ 2) F
    have : ((firstBins (A ^ 2) F).card : ℝ) ≤ F.card * 4 := by exact_mod_cast this
    linarith
  refine le_trans ?_ (tail.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1, quiet_grid X e r] with ω hω hq hbad
  change ¬ ω ∈ panelsPay X e r A _ m F at hbad
  simp only [panelsPay, mem_ofPred_eq, not_forall] at hbad
  obtain ⟨x, q, hp, ⟨a, ha, hxa⟩, hcost, hno⟩ := hbad
  let R (j : ℕ) := pieceRecord X (e + (j:ℝ) * r) r ω
  let V (j : ℕ) := max 0 (worst X r A (bin_le hA (binOf (A ^ 2) (x (j+1)))) (R j))
  let D (j : ℕ) := |(x (j+1) : ℝ) - x j| / A ^ 2
  have hD (j : ℕ) : 0 ≤ D j := by positivity
  have hcut (j : ℕ) (hj : j < m) : D j / 2 - V j ≤ pathCost X r (q j) / A := by
    obtain ⟨w, U, hw, hs⟩ := hp j hj
    have q2 := hq (j+1)
    push_cast at q2
    obtain ⟨l, hl⟩ := piece_runs (hq j) q2 hw hs
    rw [show e + ((j:ℝ) + 1) * r = e + j * r + r by ring] at hl
    exact panel_cost hω.1 (add_nonneg he (mul_nonneg j.cast_nonneg hr)) hr hA₀ hA hl
  have hsum : K * m + (1/8) * ∑ j ∈ Finset.range m, (D j + 1) < ∑ j ∈ Finset.range m, V j := by
    by_contra hle
    obtain ⟨I, hI, hhalf, hgood⟩ := Shells.Diameter.bin_average hK0 (fun j _ => hD j)
      (fun j _ => le_max_left _ _) hcut
      (by rw [← Finset.sum_div, div_le_iff₀ hA₀]; exact hcost) (not_lt.1 hle)
    refine hno ⟨I, hI, by exact_mod_cast hhalf, fun i hi => ?_⟩
    obtain ⟨g1, g2⟩ := hgood i hi
    refine ⟨(div_le_iff₀ (by positivity)).1 g1, ?_⟩
    rw [← neg_mul]
    exact (le_div_iff₀ hA₀).1 g2
  refine ⟨binOf (A ^ 2) (x 0), mem_firstBins (by positivity) ha hxa, ?_⟩
  refine le_trans ?_ (le_panels (X := X) (panelWeight X r A θ hA) e r m
    (fun i => binOf (A ^ 2) (x i)) ω)
  have h2 : ENNReal.ofReal (Real.exp (θ * (K * m))) ≤ ∏ j ∈ Finset.range m,
      ENNReal.ofReal (Real.exp (θ * (V j - D j / 8))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ0.le))
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine h2.trans (Finset.prod_le_prod fun j _ => ?_)
  exact panel_le_weight X hA hθ0.le (x j) (x (j+1)) (R j)

/-- **L:mix-diameter**, the panels. The tail E:mix-10 suffices. -/
theorem panelSupply : PanelSupply.{v} := by
  intro _ _ HD _
  obtain ⟨_, c, C, _, hc, hC, H⟩ := HD
  have hl := Real.log_nonneg (panelRow_ge c C)
  refine ⟨2 * (4 * ((1 + Real.log (panelRow c C)) / (c/2)) + 4), 4, 1, ?_, by norm_num, le_rfl,
    fun S _ X r A e m F hr hA he => ?_⟩
  · have : 0 ≤ (1 + Real.log (panelRow c C)) / (c/2) := by positivity
    linarith
  exact panels_bound (zero_le_one.trans hr) (one_pos.trans_le hA.1) (one_le_pow₀ hA.1) hc hC
    (H S X r A hr hA).1 he m F

end TetrominoDeposition.Mix.Contenders
