/-
Le Chen. The test of a short wait rarely fails, with a bound
common to all positive fractions. Book, Chapter 19 (the chance of D_r, at most 11κ). Here the
maximal inequality is the exponential one of `Mix/RedrawMax.lean`.
-/
module

public import TetrominoDeposition.Mix.SetGainSplitTarget
public import TetrominoDeposition.Mix.RedrawMax
public import TetrominoDeposition.Mix.RedrawGrid
public import TetrominoDeposition.Mix.BridgeNoise
public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Cell.StreamSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v θ c : ℝ} {b r : Time}

/-- The j-th age of the n-th grid below r. -/
def waitGrid (b r : Time) (n j : ℕ) : Time := r - b * (j / 2 ^ n)

lemma waitGrid_anti (b r : Time) (n : ℕ) : Antitone (waitGrid b r n) := fun i j h => by
  unfold waitGrid
  gcongr

/-- The noise at the i-th site leaves the level c on the n-th grid. -/
def gridLeaves (W : Ω → Noise) (b r : Time) (c : ℝ) (i : ℤ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ 2 ^ n, c ≤ |W ω i r - W ω i (waitGrid b r n j)|}

lemma gridLeaves_bound (h : CentredNoise v P N W) (hb : b ≤ r) (hθ : 0 < θ) (c : ℝ) (i : ℤ)
    (n : ℕ) : P (gridLeaves W b r c i n) ≤
      2 * ENNReal.ofReal (Real.exp (b * (θ ^ 2 * Real.exp θ / 2) - θ * c)) := by
  have hm (t : Time) : Measurable fun ω => W ω i t := h.measurable.eval.eval
  let g := waitGrid b r n
  have hg : Antitone g := waitGrid_anti b r n
  have g0 : g 0 = r := by simp [g, waitGrid]
  have g1 : (g (2^n) : ℝ) = r - b := by
    have : g (2^n) = r - b := by simp [g, waitGrid]
    rw [this, NNReal.coe_sub hb]
  let e : ℝ := θ ^ 2 * Real.exp θ / 2
  have he : 0 ≤ e := by positivity
  let V : ℕ → ℝ := fun j => ((g j : ℝ) - g (j+1)) * e
  have hd (j) : g (j+1) ≤ g j := hg j.le_succ
  have hV (j) : 0 ≤ V j := mul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hd j))) he
  have sV : ∑ j ∈ Finset.range (2^n), V j = b * e := by
    rw [← Finset.sum_mul, Finset.sum_range_sub' fun j => (g j : ℝ), g0, g1]
    ring
  have one (σ : ℝ) (hσ : |σ| = θ) :
      P {ω | ∃ j ≤ 2^n, θ * c ≤ ∑ k ∈ Finset.range j, σ * (W ω i (g k) - W ω i (g (k+1)))} ≤
        ENNReal.ofReal (Real.exp (b * e - θ * c)) := by
    rw [← sV]
    refine maximal_sum (X := fun k ω => σ * (W ω i (g k) - W ω i (g (k+1))))
      (fun k => ((hm _).sub (hm _)).const_mul σ) ?_ hV (fun k => ?_) (θ * c) (2^n)
    · exact (antitone_increments (h.increments i) hg).comp (fun _ x => σ * x)
        fun _ => measurable_id.const_mul σ
    · obtain ⟨h1,h2⟩ := h.moments i (g (k+1)) (g k) (hd k) σ
      rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal (h2.trans_eq ?_)
      rw [← sq_abs σ, hσ]
  have tel (ω : Ω) (σ : ℝ) (j : ℕ) :
      ∑ k ∈ Finset.range j, σ * (W ω i (g k) - W ω i (g (k+1))) = σ * (W ω i r - W ω i (g j)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun k => W ω i (g k), g0]
  have sub : gridLeaves W b r c i n ⊆
      {ω | ∃ j ≤ 2^n, θ * c ≤ ∑ k ∈ Finset.range j, θ * (W ω i (g k) - W ω i (g (k+1)))} ∪
      {ω | ∃ j ≤ 2^n, θ * c ≤ ∑ k ∈ Finset.range j, -θ * (W ω i (g k) - W ω i (g (k+1)))} := by
    rintro ω ⟨j,hj,hc⟩
    rcases le_abs.1 hc with k | k
    · refine Or.inl ⟨j,hj,?_⟩
      rw [tel]
      exact mul_le_mul_of_nonneg_left k hθ.le
    · refine Or.inr ⟨j,hj,?_⟩
      rw [tel, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left k hθ.le
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (one θ (abs_of_pos hθ)) (one (-θ) (by rw [abs_neg, abs_of_pos hθ]))

omit [MeasurableSpace Ω] in
/-- The grids are nested. -/
lemma gridLeaves_mono (W : Ω → Noise) (b r : Time) (c : ℝ) (i : ℤ) :
    Monotone (gridLeaves W b r c i) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro ω ⟨j,hj,hc⟩
  refine ⟨2*j,by rw [pow_succ]; omega,?_⟩
  have : waitGrid b r (n+1) (2*j) = waitGrid b r n j := by
    unfold waitGrid
    congr 2
    push_cast
    rw [pow_succ, mul_comm (2:ℝ≥0) (j:ℝ≥0), mul_div_mul_right _ _ two_ne_zero]
  rwa [this]

omit [MeasurableSpace Ω] in
/-- A càdlàg noise that leaves the level c leaves it on a grid. -/
lemma leaves_grid {ω : Ω} {i : ℤ} (hW : IsCadlag (W ω i)) (hb0 : 0 < b) {t : Time}
    (h1 : (r:ℝ) - b ≤ t) (h2 : t ≤ r) (hc : c < |W ω i r - W ω i t|) :
    ∃ n j : ℕ, j ≤ 2 ^ n ∧ c < |W ω i r - W ω i (waitGrid b r n j)| := by
  obtain ⟨δ,hδ,close⟩ := right_close hW t (half_pos (sub_pos.2 hc))
  have hb' : (0:ℝ) < b := hb0
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b:ℝ)/δ) one_lt_two
  have hp : (0:ℝ) < 2^n := by positivity
  let u : ℝ := b / 2^n
  have hu : 0 < u := by positivity
  have huδ : u ≤ δ := by
    rw [div_lt_iff₀ hδ] at hn
    rw [div_le_iff₀ hp]
    linarith
  have h2' : (t:ℝ) ≤ r := h2
  let j := ⌊((r:ℝ) - t) / u⌋₊
  have hx : 0 ≤ ((r:ℝ) - t) / u := div_nonneg (by linarith) hu.le
  have j1 : (j:ℝ) * u ≤ r - t := (le_div_iff₀ hu).1 (Nat.floor_le hx)
  have j2 : (r:ℝ) - t < (j + 1) * u := (div_lt_iff₀ hu).1 (Nat.lt_floor_add_one _)
  have hj : j ≤ 2^n := by
    have : (j:ℝ) * u ≤ 2^n * u := by
      have e : (2:ℝ)^n * u = b := by simp only [u]; field_simp
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hu
  have val : (waitGrid b r n j : ℝ) = r - j * u := by
    have e : ((b * (j / 2^n) : ℝ≥0) : ℝ) = j * u := by
      push_cast
      simp only [u]
      ring
    have l : b * (j / 2^n) ≤ r := by
      rw [← NNReal.coe_le_coe, e]
      linarith [t.coe_nonneg]
    unfold waitGrid
    rw [NNReal.coe_sub l, e]
  refine ⟨n,j,hj,?_⟩
  have k := close (waitGrid b r n j) (by rw [← NNReal.coe_le_coe, val]; linarith)
    (by rw [val]; linarith)
  have tri : |W ω i r - W ω i t| ≤ |W ω i r - W ω i (waitGrid b r n j)| +
      |W ω i (waitGrid b r n j) - W ω i t| := abs_sub_le _ _ _
  linarith

/-- The noise of one site leaves the level c during a time b with a small chance. -/
theorem noise_leaves (h : CentredNoise v P N W) (hb0 : 0 < b) (hb : b ≤ r) (hθ : 0 < θ) (c : ℝ)
    (i : ℤ) : P {ω | ∃ t : Time, (r:ℝ) - b ≤ t ∧ t ≤ r ∧ c < |W ω i r - W ω i t|} ≤
      2 * ENNReal.ofReal (Real.exp (b * (θ ^ 2 * Real.exp θ / 2) - θ * c)) := by
  calc _ ≤ P (⋃ n, gridLeaves W b r c i n) := by
        refine measure_mono_ae ?_
        filter_upwards [h.cadlag] with ω hω
        rintro ⟨t,h1,h2,hc⟩
        obtain ⟨n,j,hj,k⟩ := leaves_grid (hω i) hb0 h1 h2 hc
        exact mem_iUnion.2 ⟨n,j,hj,k.le⟩
    _ = ⨆ n, P (gridLeaves W b r c i n) := (gridLeaves_mono W b r c i).measure_iUnion
    _ ≤ _ := iSup_le fun n => gridLeaves_bound h hb hθ c i n

end Noise

/-- A Poisson count of mean x is positive with probability at most x. -/
lemma count_moves {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → ℕ} {x : ℝ≥0} (h : HasLaw M (poissonMeasure x) P) : P {ω | M ω ≠ 0} ≤ x := by
  have e : P {ω | M ω ≠ 0} = poissonMeasure x {0}ᶜ := by
    rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable .of_discrete]
    rfl
  rw [e, ← ofReal_measureReal, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    poissonMeasure_real_singleton]
  refine (ENNReal.ofReal_le_ofReal (q := (x:ℝ)) ?_).trans_eq (ENNReal.ofReal_coe_nnreal)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  linarith [Real.add_one_le_exp (-(x:ℝ))]

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {κ : ℝ} {r : Time}

/-- The marks of one colour at one site move during the wait with probability at most the mean. -/
lemma marks_move (hκ : 0 ≤ κ) (e : Bool) (i : ℤ) {y : ℝ}
    (hy : (Cell.intensity X.α e : ℝ) * (κ / X.α) ≤ y) (hr : κ ≤ r) :
    X.law {ω | Cell.stream e (X.N ω) (X.B ω) i (X.physical (r - κ)) ≠
      Cell.stream e (X.N ω) (X.B ω) i (X.physical r)} ≤ ENNReal.ofReal y := by
  have hp := X.pos
  have hs : X.physical (r - κ) ≤ X.physical r :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (by linarith) hp.le)
  have hl := Cell.stream_law X.clocks i e hs
  have sub : {ω | Cell.stream e (X.N ω) (X.B ω) i (X.physical (r - κ)) ≠
      Cell.stream e (X.N ω) (X.B ω) i (X.physical r)} ≤ᵐ[X.law]
      {ω | Cell.stream e (X.N ω) (X.B ω) i (X.physical r) -
        Cell.stream e (X.N ω) (X.B ω) i (X.physical (r - κ)) ≠ 0} := by
    obtain ⟨-,-,-,-,h,-⟩ := Cell.independentStreams.2 X.α S X.law X.N X.B X.clocks
    filter_upwards [h] with ω hω hne
    have := (hω.2 e i).2.1 hs
    change _ - _ ≠ 0
    change _ ≠ _ at hne
    omega
  refine (measure_mono_ae sub).trans ((count_moves hl).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hy)
  rw [NNReal.coe_mul, NNReal.coe_sub hs]
  congr 1
  rw [physical_cast X r.coe_nonneg, physical_cast X (by linarith)]
  ring

/-- The chance that the wait test fails: nine E clocks and two tests of the noise. -/
theorem wait_chance (hκ : 0 < κ) (hr : κ ≤ r) {θ : ℝ} (hθ : 0 < θ) (i : ℤ) :
    X.law (waitFails X κ r i) ≤ 9 * ENNReal.ofReal κ + 2 * (ENNReal.ofReal κ +
      2 * ENNReal.ofReal (Real.exp (κ/2 * (θ ^ 2 * Real.exp θ / 2) - θ * 4))) := by
  have hp := X.pos
  have hrκ : 0 ≤ (r:ℝ) - κ := by linarith
  set E := 2 * ENNReal.ofReal (Real.exp (κ/2 * (θ ^ 2 * Real.exp θ / 2) - θ * 4)) with hE
  have noise (j : ℤ) : X.law (noiseFails X κ r j) ≤ ENNReal.ofReal κ + E := by
    unfold noiseFails
    split_ifs with ha
    · refine (marks_move X hκ.le false j ?_ hr).trans le_self_add
      have : (Cell.intensity X.α false : ℝ) = 1 - X.α := by
        change ((1 - Cell.fraction X.α : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_sub (show Cell.fraction X.α ≤ 1 from NNReal.coe_le_coe.mp X.α.2.2)]
        rfl
      rw [this, ← mul_div_assoc, div_le_iff₀ hp]
      nlinarith
    · refine le_trans (le_trans (le_of_eq ?_) (noise_leaves (b := (κ/2).toNNReal) (r := r)
        (Bridge.noise_law X) (Real.toNNReal_pos.2 (by linarith)) ?_ hθ 4 j)) ?_
      · congr 1
        ext ω
        simp only [mem_ofPred_eq, Real.coe_toNNReal _ (show 0 ≤ κ/2 by linarith),
          Real.toNNReal_coe, NNReal.coe_le_coe]
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
        linarith
      · rw [Real.coe_toNNReal _ (show 0 ≤ κ/2 by linarith)]
        exact le_add_self
  have clocks : X.law {ω | ∃ j : ℤ, |j - i| ≤ 4 ∧
      eClocks X ω j (r - κ).toNNReal ≠ eClocks X ω j (r:ℝ).toNNReal} ≤ 9 * ENNReal.ofReal κ := by
    have sub : {ω | ∃ j : ℤ, |j - i| ≤ 4 ∧
        eClocks X ω j (r - κ).toNNReal ≠ eClocks X ω j (r:ℝ).toNNReal} ⊆
        ⋃ j ∈ Finset.Icc (i-4) (i+4), {ω | Cell.stream true (X.N ω) (X.B ω) j
          (X.physical (r - κ)) ≠ Cell.stream true (X.N ω) (X.B ω) j (X.physical r)} := by
      rintro ω ⟨j,hj,h⟩
      refine mem_iUnion₂.2 ⟨j,Finset.mem_Icc.2 ?_,?_⟩
      · have := abs_le.1 hj
        omega
      · change _ ≠ _
        simpa only [eClocks, Real.coe_toNNReal _ hrκ, Real.toNNReal_coe] using h
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => marks_move X hκ.le true j (y := κ) ?_ hr).trans ?_
    · have : (Cell.intensity X.α true : ℝ) = X.α := rfl
      rw [this, mul_div_cancel₀ _ hp.ne']
    · rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have : (i + 4 + 1 - (i - 4)).toNat = 9 := by omega
      rw [this]
      norm_num
  unfold waitFails
  refine (measure_union_le _ _).trans (add_le_add clocks ((measure_union_le _ _).trans ?_))
  rw [two_mul]
  exact add_le_add (noise i) (noise (i+1))

/-- **The wait test rarely fails.** The bound on κ depends on the error alone. -/
theorem wait_small {ε : ℝ} (hε : 0 < ε) : ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (S : Type*) [MeasurableSpace S] (X : Diagram S) (κ : ℝ) (r : Time), 0 < κ → κ ≤ κ₀ →
      κ ≤ r → ∀ i : ℤ, X.law (waitFails X κ r i) ≤ ENNReal.ofReal ε := by
  -- first θ, then κ
  obtain ⟨θ,hθ,h1⟩ : ∃ θ : ℝ, 0 < θ ∧ 4 * Real.exp (1 - θ * 4) ≤ ε/2 := by
    refine ⟨1 + |Real.log (ε/8)|,by positivity,?_⟩
    have h : Real.exp (1 - (1 + |Real.log (ε/8)|) * 4) ≤ ε/8 := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      have := neg_abs_le (Real.log (ε/8))
      linarith [abs_nonneg (Real.log (ε/8))]
    linarith
  let B := θ ^ 2 * Real.exp θ / 2
  have hB : 0 < B := by positivity
  refine ⟨min (2/B) (ε/22),by positivity,fun S _ X κ r hκ hκ0 hr i => ?_⟩
  have k1 : κ/2 * B ≤ 1 := by
    have := (le_div_iff₀ hB).1 (hκ0.trans (min_le_left _ _))
    linarith
  have k2 := hκ0.trans (min_le_right _ _)
  refine (wait_chance X hκ hr hθ i).trans ?_
  have e9 : (9:ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
  have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have p := Real.exp_pos (κ/2 * (θ ^ 2 * Real.exp θ / 2) - θ * 4)
  rw [e9, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hκ.le (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k3 : Real.exp (κ/2 * (θ ^ 2 * Real.exp θ / 2) - θ * 4) ≤ Real.exp (1 - θ * 4) :=
    Real.exp_le_exp.2 (by change κ/2 * B - _ ≤ _; linarith)
  linarith

end TetrominoDeposition.Mix
