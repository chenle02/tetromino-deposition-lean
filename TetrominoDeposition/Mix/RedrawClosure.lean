/-
Le Chen. Proof of L:mix-redraw, last part: the sum over the words, the
number of steps, and the choice of the constants. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RedrawTarget
public import TetrominoDeposition.Mix.RedrawWord
public import TetrominoDeposition.Mix.RedrawMesh

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {A B : Time} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise}

/-- The words of all lengths, weighted by the probability that the path follows them. -/
lemma words_mass (T : ℝ≥0) :
    ∑' k : ℕ, ∑ _d ∈ moveWords k, poissonMeasure T {k} = ENNReal.ofReal (Real.exp (2 * T)) := by
  have h1 (k : ℕ) : ∑ _d ∈ moveWords k, poissonMeasure T {k} =
      ENNReal.ofReal (Real.exp (-T) * ((3 * (T : ℝ)) ^ k / k.factorial)) := by
    rw [Finset.sum_const, moveWords_card, poissonMeasure_singleton, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [mul_pow]; ring
  have h2 := (NormedSpace.expSeries_div_hasSum_exp (3 * (T : ℝ))).mul_left (Real.exp (-T))
  rw [← Real.exp_eq_exp_ℝ] at h2
  rw [tsum_congr h1, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h2.summable,
    h2.tsum_eq, ← Real.exp_add]
  congr 2; ring

/-- Some path from the latest age has large noise at some age. -/
theorem loud_prob (h : StickyNoise P N W) (hAB : A ≤ B) (x : ℤ) (c : ℝ) :
    P {ω | ∃ v ∈ Icc A B, ∃ d y q, NoiseRoute 0 (N ω) (W ω) v true B x d y q ∧ c < |q|} ≤
      ENNReal.ofReal (2 * Real.exp ((2 + Real.exp 1 / 2) * ((B : ℝ) - A) - c)) := by
  let b := ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((B : ℝ) - A) - c))
  let E : List ℤ → Set Ω := fun d => {ω | N ω ∈ fullWord A B x d ∧ ∀ᶠ m in atTop, ∃ j ≤ 2^m,
      c ≤ |∑ i ∈ Finset.range j, cellTerm (halves A B m) (fun i => stepsAt B x d (N ω) (halves A B m i))
        (fun i => tracedSites d x (stepsAt B x d (N ω) (halves A B m i))) (W ω) i|}
  have hE (d) : P (E d) ≤ poissonMeasure (B - A) {d.length} * b := by
    rw [← fullWord_mass h.clocks hAB x d]
    exact mesh_prob h hAB (fullWord_meas A B x d) (K := fun n s => stepsAt B x d n s)
      (stepsAt_meas B x d) (tracedSites d x) c
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ v ∈ Icc A B, ∃ d y q,
      NoiseRoute 0 (N ω) (W ω) v true B x d y q ∧ c < |q|} →
      ω ∈ ⋃ k, ⋃ d ∈ moveWords k, E d := by
    filter_upwards [regular_ae h.clocks, h.cadlag] with ω hn hw
    rintro ⟨v, hv, d, y, q, hr, hq⟩
    obtain ⟨d', y', q', hr', hp⟩ := hr.extend hn hv.1 hv.2
    refine mem_iUnion.mpr ⟨_, mem_iUnion₂.mpr ⟨d', hr'.word, hr'.full hn, ?_⟩⟩
    exact mesh_sees hw hAB hv hr hq (K := fun s => stepsAt B x d' (N ω) s)
      (f := tracedSites d' x) fun g i hi => tracks_path hn hr hp g hi
  calc _ ≤ P (⋃ k, ⋃ d ∈ moveWords k, E d) := measure_mono_ae hsub
    _ ≤ ∑' k, ∑ d ∈ moveWords k, P (E d) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun k => measure_biUnion_finset_le _ _)
    _ ≤ ∑' k, (∑ _d ∈ moveWords k, poissonMeasure (B - A) {k}) * b := by
      refine tsum_le_tsum fun k => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun d hd => (hE d).trans_eq (by rw [word_length hd])
    _ = _ := by
      rw [ENNReal.tsum_mul_right, words_mass, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        NNReal.coe_sub hAB, mul_left_comm, ← Real.exp_add]
      congr 3; ring

/-- The noise at one site is large at some age. -/
theorem still_prob (h : StickyNoise P N W) (hAB : A ≤ B) (x : ℤ) (c : ℝ) :
    P {ω | ∃ v ∈ Icc A B, c < |W ω x B - W ω x v|} ≤
      ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((B : ℝ) - A) - c)) := by
  have h1 := mesh_prob h hAB MeasurableSet.univ (K := fun _ _ => 0) (fun _ => measurable_const)
    (fun _ => x) c
  rw [preimage_univ, measure_univ, one_mul] at h1
  refine le_trans (measure_mono_ae ?_) h1
  filter_upwards [h.cadlag] with ω hw
  rintro ⟨v, hv, hc⟩
  have no (u : Time) : ¬ ring (fun _ _ => 0) x u := by simp [ring]
  have stop (s : Time) : NoiseRoute 0 (fun _ _ => 0) (W ω) s true B x [] x (W ω x B - W ω x s) :=
    NoiseRoute.stop fun u _ => no u
  exact ⟨mem_univ _, mesh_sees hw hAB hv (stop v) hc (K := fun _ => 0) (f := fun _ => x)
    fun g i _ => ⟨[], x, _, stop _, List.nil_prefix, rfl, rfl⟩⟩

/-- Some path from the latest age has more than J steps. -/
theorem long_prob (h : StickyNoise P N W) (hAB : A ≤ B) (x : ℤ) (J : ℕ) :
    P {ω | ∃ v ∈ Icc A B, ∃ d y q, NoiseRoute 0 (N ω) (W ω) v true B x d y q ∧ J < d.length} ≤
      ENNReal.ofReal ((3 * ((B : ℝ) - A)) ^ (J+1) / (J+1).factorial) := by
  have h1 := ((noise_count h.clocks W 0 hAB x).2 (J+1)).2.2
  refine le_trans (measure_mono_ae ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (measureReal_nonneg.trans h1)).mpr h1)
  filter_upwards [regular_ae h.clocks] with ω hn
  rintro ⟨v, hv, d, y, q, hr, hJ⟩
  obtain ⟨d', y', q', hr', hp⟩ := hr.extend hn hv.1 hv.2
  exact ⟨⟨d', y', q'⟩, hr', Nat.succ_le_of_lt (hJ.trans_le hp.length_le)⟩

lemma depth_number {R s : ℝ} {j : ℕ} (hs : 0 ≤ s) (hsR : s ≤ 6 * R) (hj : 30 * R ≤ j) :
    s ^ j / j.factorial ≤ Real.exp (-3 * R) := by
  have h1 : (1/5 : ℝ) ≤ Real.exp (-1.1) := by
    have h2 := Real.add_one_le_exp (-0.1 : ℝ)
    have h3 := Real.exp_neg_one_gt_d9
    rw [show (-1.1 : ℝ) = -1 + -0.1 by norm_num, Real.exp_add]
    nlinarith
  have h4 := Real.pow_div_factorial_le_exp (5 * s) (by positivity) j
  calc s ^ j / j.factorial = (1/5) ^ j * ((5 * s) ^ j / j.factorial) := by
        rw [mul_pow, one_div, inv_pow]; field_simp
    _ ≤ Real.exp (-1.1) ^ j * Real.exp (5 * s) := by gcongr
    _ = Real.exp (j * (-1.1) + 5 * s) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma three_numbers {R T : ℝ} (hR : 1 ≤ R) (hT : T ≤ 2 * R) :
    2 * Real.exp ((2 + Real.exp 1 / 2) * T - 10 * R) +
      2 * Real.exp (Real.exp 1 / 2 * (T + 1) - 10 * R) ≤ 2 * Real.exp (-3 * R) := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 := Real.exp_pos 1
  have h1 : Real.exp ((2 + Real.exp 1 / 2) * T - 10 * R) ≤ Real.exp (-3 * R) * Real.exp (-0.28) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (Real.exp 1 / 2 * (T + 1) - 10 * R) ≤ Real.exp (-3 * R) * Real.exp (-2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-0.28) ≤ 0.8 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (0.28 : ℝ)))
  have h4 : Real.exp (-2) ≤ 0.2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num)
      (le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)))
  have h5 := Real.exp_pos (-3 * R)
  nlinarith

/-- L:mix-redraw. -/
theorem redrawBound : RedrawBound := by
  intro Ω _ P _ N W h R A B Y hR hAB hT
  have hAB' : (A : ℝ) ≤ B := NNReal.coe_le_coe.mpr hAB
  let A' : Time := A - 1
  have hA : A' ≤ A := tsub_le_self
  have hA0 : A' = A → A = 0 := fun h0 => by
    by_contra h1
    exact (tsub_lt_self (pos_iff_ne_zero.mpr h1) one_pos).ne h0
  have hT' : (B : ℝ) - A' ≤ B - A + 1 := by
    have : (A : ℝ) - 1 ≤ A' := by rw [NNReal.coe_sub_def]; exact le_max_left _ _
    linarith
  let J := ⌊30 * R⌋₊
  have hJ : (J : ℝ) ≤ 30 * R := Nat.floor_le (by linarith)
  have hJ' : 30 * R ≤ (J + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  let E₁ : ℤ → Set Ω := fun x =>
    {ω | ∃ v ∈ Icc A B, ∃ d y q, NoiseRoute 0 (N ω) (W ω) v true B x d y q ∧ 10 * R < |q|}
  let E₂ : ℤ → Set Ω := fun x => {ω | ∃ v ∈ Icc A' B, 10 * R < |W ω x B - W ω x v|}
  let E₃ : ℤ → Set Ω := fun x =>
    {ω | ∃ v ∈ Icc A B, ∃ d y q, NoiseRoute 0 (N ω) (W ω) v true B x d y q ∧ J < d.length}
  have hE (x : ℤ) : P (E₁ x ∪ E₂ x ∪ E₃ x) ≤ ENNReal.ofReal (3 * Real.exp (-3 * R)) := by
    have h2 : P (E₂ x) ≤ ENNReal.ofReal
        (2 * Real.exp (Real.exp 1 / 2 * ((B : ℝ) - A + 1) - 10 * R)) := by
      refine (still_prob h (hA.trans hAB) x (10 * R)).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
    have h3 : P (E₃ x) ≤ ENNReal.ofReal (Real.exp (-3 * R)) :=
      (long_prob h hAB x J).trans (ENNReal.ofReal_le_ofReal
        (depth_number (by linarith) (by linarith) hJ'))
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add (loud_prob h hAB x (10 * R)) h2)) h3).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [three_numbers hR hT])
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ ∀ x ∈ Y, ∀ t ∈ Icc A B, ∀ a ∈ Icc A t,
        ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ), NoiseRoute 0 (N ω) (W ω) a e t x c y q →
          (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R} →
      ω ∈ ⋃ x ∈ Y, (E₁ x ∪ E₂ x ∪ E₃ x) := by
    filter_upwards [regular_ae h.clocks, h.cadlag] with ω hn hw hbad
    by_contra hgood
    refine hbad fun x hx t ht a ha e c y q hr => ?_
    have hx' : ω ∉ E₁ x ∪ E₂ x ∪ E₃ x := fun h1 => hgood (mem_iUnion₂.mpr ⟨x, hx, h1⟩)
    have n1 : ω ∉ E₁ x := fun h1 => hx' (Or.inl (Or.inl h1))
    have n2 : ω ∉ E₂ x := fun h1 => hx' (Or.inl (Or.inr h1))
    have n3 : ω ∉ E₃ x := fun h1 => hx' (Or.inr h1)
    obtain ⟨h1, h2⟩ := segment_bound hn (hw x) hA hA0 (J := J) (b := 10 * R)
      (fun v hv d y q hr => ⟨not_lt.mp fun h1 => n3 ⟨v, hv, d, y, q, hr, h1⟩,
        not_lt.mp fun h1 => n1 ⟨v, hv, d, y, q, hr, h1⟩⟩)
      (fun v hv => not_lt.mp fun h1 => n2 ⟨v, hv, h1⟩) ht ha hr
    have h3 : (c.length : ℝ) ≤ 30 * R := (Nat.cast_le.mpr h1).trans hJ
    exact ⟨h3, hr.reach.trans h3, h2.trans_eq (by ring)⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ P (⋃ x ∈ Y, (E₁ x ∪ E₂ x ∪ E₃ x)) := measure_mono_ae hsub
    _ ≤ ∑ x ∈ Y, P (E₁ x ∪ E₂ x ∪ E₃ x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ Y, ENNReal.ofReal (3 * Real.exp (-3 * R)) := Finset.sum_le_sum fun x _ => hE x
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

end TetrominoDeposition.Mix
