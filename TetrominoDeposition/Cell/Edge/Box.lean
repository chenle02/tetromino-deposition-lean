/-
Le Chen. The edge chord, module 5: the box estimate E:power-edge-box and the path bounds
E:power-edge-both. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.LongPath
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical

/-! ### Fewer lists: signs only on the nonzero increments -/

/-- The value at zero is taken once, every other absolute value at most twice. -/
lemma sum_natAbs_le' (V : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.Icc (-(V:ℤ)) V, f s.natAbs ≤ f 0 + 2 * ∑ i ∈ range V, f (i + 1) := by
  have hmaps : ∀ s ∈ Finset.Icc (-(V:ℤ)) V, s.natAbs ∈ range (V + 1) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  have hfib : ∀ m : ℕ, ((Finset.Icc (-(V:ℤ)) V).filter fun s => s.natAbs = m).card ≤
      if m = 0 then 1 else 2 := by
    intro m
    split_ifs with hm
    · subst hm
      have : ((Finset.Icc (-(V:ℤ)) V).filter fun s => s.natAbs = 0) ⊆ {0} := by
        intro s hs; simp only [mem_filter] at hs; simp only [mem_singleton]; omega
      exact (card_le_card this).trans (by simp)
    · have : ((Finset.Icc (-(V:ℤ)) V).filter fun s => s.natAbs = m) ⊆ {(m:ℤ), -(m:ℤ)} := by
        intro s hs
        simp only [mem_filter] at hs
        simp only [mem_insert, mem_singleton]; omega
      exact (card_le_card this).trans (card_insert_le _ _)
  have hterm : ∀ m : ℕ, ∑ s ∈ (Finset.Icc (-(V:ℤ)) V).filter (fun s => s.natAbs = m),
      f s.natAbs = ((Finset.Icc (-(V:ℤ)) V).filter fun s => s.natAbs = m).card * f m := by
    intro m
    rw [Finset.sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2], sum_const, smul_eq_mul]
  simp only [hterm]
  gcongr with i
  · have := hfib 0; simp only [ite_true] at this
    calc _ ≤ 1 * f 0 := by gcongr
      _ = f 0 := one_mul _
  · have := hfib (i + 1); simp only [Nat.add_one_ne_zero, ite_false] at this
    gcongr

/-- Stars and bars with signs on the nonzero entries only:
at most 2^V C(V+l, l) sequences of length l with absolute sum at most V. -/
lemma card_signedBall_le' (l V : ℕ) : (signedBall l V).card ≤ 2 ^ V * (V + l).choose l := by
  induction l generalizing V with
  | zero =>
    calc (signedBall 0 V).card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card :=
          card_le_card (subset_univ _)
      _ = 1 := by simp
      _ ≤ _ := by simp only [Nat.choose_zero_right, mul_one]; exact Nat.one_le_two_pow
  | succ l ih =>
    have hsub : signedBall (l + 1) V ⊆ (Finset.Icc (-(V:ℤ)) V).biUnion fun s₀ =>
        (signedBall l (V - s₀.natAbs)).image (consZ s₀) := by
      intro s hs
      obtain ⟨hb, hsum⟩ := mem_signedBall.mp hs
      rw [Fin.sum_univ_succ] at hsum
      refine mem_biUnion.mpr ⟨s 0, hb 0, mem_image.mpr ⟨Fin.tail s, ?_, Fin.cons_self_tail s⟩⟩
      apply mem_signedBall_of
      have h0 : |s 0| ≤ V := by
        have := Finset.sum_nonneg (s := (univ : Finset (Fin l)))
          (f := fun i => |s i.succ|) fun _ _ => abs_nonneg _
        linarith
      have hc : (((V - (s 0).natAbs : ℕ)) : ℤ) = V - |s 0| := by
        have hn : (s 0).natAbs ≤ V := by zify; exact h0
        rw [Nat.cast_sub hn, Int.natCast_natAbs]
      rw [hc]; simp only [Fin.tail]; linarith
    set f : ℕ → ℕ := fun m => 2 ^ (V - m) * (V - m + l).choose l
    have hstep : ∀ i ∈ range V, 2 * f (i + 1) ≤ 2 ^ V * (V - (i + 1) + l).choose l := by
      intro i hi
      have hi' := mem_range.mp hi
      simp only [f]
      rw [← mul_assoc]
      gcongr
      calc 2 * 2 ^ (V - (i + 1)) = 2 ^ (V - (i + 1) + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (signedBall (l + 1) V).card
        ≤ ∑ s₀ ∈ Finset.Icc (-(V:ℤ)) V, ((signedBall l (V - s₀.natAbs)).image (consZ s₀)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ s₀ ∈ Finset.Icc (-(V:ℤ)) V, f s₀.natAbs :=
          Finset.sum_le_sum fun s₀ _ => card_image_le.trans (ih _)
      _ ≤ f 0 + 2 * ∑ i ∈ range V, f (i + 1) := sum_natAbs_le' V f
      _ ≤ 2 ^ V * (V - 0 + l).choose l + ∑ i ∈ range V, 2 ^ V * (V - (i + 1) + l).choose l := by
          rw [Finset.mul_sum]
          exact add_le_add (by simp [f]) (Finset.sum_le_sum hstep)
      _ = 2 ^ V * ∑ m ∈ range (V + 1), (V - m + l).choose l := by
          rw [Finset.sum_range_succ' (fun m => (V - m + l).choose l), mul_add,
            Finset.mul_sum]; ring
      _ = 2 ^ V * (V + (l + 1)).choose (l + 1) := by
          rw [sum_choose_reflect]; ring_nf

/-- The binomial bound C(n,m) x^m ≤ (1+x)^n. -/
lemma choose_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    (n.choose m : ℝ) * x ^ m ≤ (1 + x) ^ n := by
  rcases le_or_gt m n with hmn | hmn
  · rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun j => x ^ j * 1 ^ (n - j) * (n.choose j : ℝ))
      (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hmn))
    simpa [mul_comm] using this
  · rw [Nat.choose_eq_zero_of_lt hmn]; simp only [Nat.cast_zero, zero_mul]; positivity

/-- The number of lists, in the form used against an exponential rate:
2^m C(k+m, m) ≤ (4/x)^m e^{x k} for 0 < x ≤ 1. -/
lemma lists_count_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (k m : ℕ) :
    ((2:ℝ) ^ m * ((m + k).choose k : ℕ)) ≤ (4 / x) ^ m * Real.exp (x * k) := by
  have h1 := choose_mul_pow_le hx.le (m + k) m
  rw [Nat.choose_symm_add] at h1
  have hxm : 0 < x ^ m := pow_pos hx m
  have hc : ((m + k).choose k : ℝ) ≤ (1 + x) ^ (m + k) / x ^ m := by
    rw [le_div_iff₀ hxm]; exact h1
  have he : (1 + x) ^ k ≤ Real.exp (x * k) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = Real.exp (x * k) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : (1 + x) ^ m ≤ 2 ^ m := by gcongr; linarith
  calc (2:ℝ) ^ m * ((m + k).choose k : ℕ) ≤ 2 ^ m * ((1 + x) ^ (m + k) / x ^ m) := by
        gcongr
    _ = (2 * (1 + x) / x) ^ m * (1 + x) ^ k := by
        rw [div_pow, mul_pow, pow_add]; field_simp
    _ ≤ (4 / x) ^ m * Real.exp (x * k) := by
        gcongr
        linarith

/-! ### Hoeffding along one list, and over a family of lists -/

section Hoeff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hoeffding along one fixed list of boxes: independent rows, values in [-c, c],
means at most -μ. The sum exceeds -μk/2 with probability at most e^{-kμ²/(8c²)}. -/
theorem list_hoeffding {W : ℕ → ℤ → Ω → ℝ} (hind : iIndepFun (row W) P)
    (hmeas : ∀ i j, Measurable (W i j)) {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hb : ∀ i j ω, |W i j ω| ≤ c) (hm : ∀ i j, ∫ ω, W i j ω ∂P ≤ -μ) (L : ℕ → ℤ) (k : ℕ) :
    P.real {ω | -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L i) ω} ≤
      Real.exp (-(k * μ ^ 2) / (8 * c ^ 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, zero_mul, neg_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  set m : ℕ → ℝ := fun i => ∫ ω, W i (L i) ω ∂P
  set X : ℕ → Ω → ℝ := fun i ω => W i (L i) ω - m i
  have hX : iIndepFun X P := by
    have := hind.comp (fun i (r : ℤ → ℝ) => r (L i) - m i)
      (fun i => (measurable_pi_apply (L i)).sub_const _)
    exact this
  set cc : ℝ≥0 := (‖c - -c‖₊ / 2) ^ 2
  have hcc : (cc : ℝ) = c ^ 2 := by
    simp only [cc, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat]
    rw [abs_of_pos (by linarith)]; ring
  have hsub : ∀ i < k, HasSubgaussianMGF (X i) cc P := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := W i (L i)) (a := -c) (b := c)
      (hmeas i (L i)).aemeasurable
      (Filter.Eventually.of_forall fun ω => abs_le.mp (hb i (L i) ω))
    exact h
  have hε : 0 ≤ μ * k / 2 := by positivity
  have hH := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hX hsub hε
  have hset : {ω | -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L i) ω} ⊆
      {ω | μ * k / 2 ≤ ∑ i ∈ range k, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hms : ∑ i ∈ range k, m i ≤ -(μ * k) := by
      calc ∑ i ∈ range k, m i ≤ ∑ _i ∈ range k, -μ := Finset.sum_le_sum fun i _ => hm i (L i)
        _ = -(μ * k) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have : ∑ i ∈ range k, X i ω = ∑ i ∈ range k, W i (L i) ω - ∑ i ∈ range k, m i := by
      simp only [X, Finset.sum_sub_distrib]
    rw [this]; linarith
  refine (measureReal_mono hset).trans (hH.trans (le_of_eq ?_))
  rw [hcc]
  congr 1
  have hk' : (k:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Hoeffding over a finite family of lists, by the union bound. -/
theorem lists_hoeffding {W : ℕ → ℤ → Ω → ℝ} (hind : iIndepFun (row W) P)
    (hmeas : ∀ i j, Measurable (W i j)) {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hb : ∀ i j ω, |W i j ω| ≤ c) (hm : ∀ i j, ∫ ω, W i j ω ∂P ≤ -μ)
    {ι : Type*} (S : Finset ι) (L : ι → ℕ → ℤ) (k : ℕ) :
    P.real {ω | ∃ s ∈ S, -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L s i) ω} ≤
      S.card * Real.exp (-(k * μ ^ 2) / (8 * c ^ 2)) := by
  have hset : {ω | ∃ s ∈ S, -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L s i) ω} =
      ⋃ s ∈ S, {ω | -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L s i) ω} := by
    ext ω; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le S _).trans ?_
  calc ∑ s ∈ S, P.real {ω | -(μ * k) / 2 ≤ ∑ i ∈ range k, W i (L s i) ω}
      ≤ ∑ _s ∈ S, Real.exp (-(k * μ ^ 2) / (8 * c ^ 2)) :=
        Finset.sum_le_sum fun s _ => list_hoeffding hind hmeas hc hμ hb hm (L s) k
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Hoeff

/-! ### Lazy centre tracking (the centre lists of E:power-edge-box)

The centre stays put while the point is within h of it, and otherwise jumps to the
nearest multiple of h. The potential |q_i - h c_i| pays for the jumps. -/

/-- The lazily tracked centre, in units of h. -/
def centre (h : ℝ) (q : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => if |q (i + 1) - h * centre h q i| ≤ h then centre h q i else round (q (i + 1) / h)

lemma centre_close {h : ℝ} (hh : 0 < h) {q : ℕ → ℝ} (h0 : |q 0| ≤ h) :
    ∀ i, |q i - h * centre h q i| ≤ h
  | 0 => by simpa [centre] using h0
  | i + 1 => by
    simp only [centre]
    split_ifs with hc
    · exact hc
    · have hr := abs_sub_round (q (i + 1) / h)
      have he : q (i + 1) - h * (round (q (i + 1) / h) : ℝ) =
          h * (q (i + 1) / h - round (q (i + 1) / h)) := by field_simp
      rw [he, abs_mul, abs_of_pos hh]
      nlinarith

/-- One step of the amortized count. -/
lemma centre_step {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (i : ℕ) :
    h * |((centre h q (i + 1) : ℝ) - centre h q i)| ≤
      3 * (|q (i + 1) - q i| + |q i - h * centre h q i| -
        |q (i + 1) - h * centre h q (i + 1)|) := by
  set c := centre h q i
  have htri : |q (i + 1) - h * c| ≤ |q (i + 1) - q i| + |q i - h * c| := by
    have := abs_add_le (q (i + 1) - q i) (q i - h * c); ring_nf at this ⊢; linarith
  by_cases hc : |q (i + 1) - h * c| ≤ h
  · have he : centre h q (i + 1) = c := by simp [centre, c, hc]
    rw [he, sub_self, abs_zero, mul_zero]
    linarith
  · have he : centre h q (i + 1) = round (q (i + 1) / h) := by
      simp [centre, c, hc]
    rw [he]
    set c' := round (q (i + 1) / h)
    have hr := abs_sub_round (q (i + 1) / h)
    have hclose : |q (i + 1) - h * c'| ≤ h / 2 := by
      have e : q (i + 1) - h * (c' : ℝ) = h * (q (i + 1) / h - c') := by field_simp
      rw [e, abs_mul, abs_of_pos hh]; nlinarith
    have hjump : h * |(c' : ℝ) - c| ≤ |q (i + 1) - h * c'| + |q (i + 1) - h * c| := by
      have e : h * |(c' : ℝ) - c| = |(h * c' - q (i + 1)) + (q (i + 1) - h * c)| := by
        rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh]; ring_nf
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm (h * (c' : ℝ))]
    rw [not_le] at hc
    linarith

/-- The total number of centre moves, in units of h, is at most three times the
total variation divided by h. -/
lemma centre_variation {h : ℝ} (hh : 0 < h) {q : ℕ → ℝ} (h0 : q 0 = 0) (k : ℕ) :
    h * ∑ i ∈ range k, |((centre h q (i + 1) : ℝ) - centre h q i)| ≤
      3 * ∑ i ∈ range k, |q (i + 1) - q i| := by
  set Φ : ℕ → ℝ := fun i => |q i - h * centre h q i|
  have hΦ0 : Φ 0 = 0 := by simp [Φ, centre, h0]
  have hΦ : ∀ i, 0 ≤ Φ i := fun i => abs_nonneg _
  have htel : ∑ i ∈ range k, (Φ i - Φ (i + 1)) = Φ 0 - Φ k := by
    rw [Finset.sum_range_sub']
  rw [Finset.mul_sum]
  calc ∑ i ∈ range k, h * |((centre h q (i + 1) : ℝ) - centre h q i)|
      ≤ ∑ i ∈ range k, 3 * (|q (i + 1) - q i| + Φ i - Φ (i + 1)) :=
        Finset.sum_le_sum fun i _ => centre_step hh q i
    _ = 3 * ∑ i ∈ range k, |q (i + 1) - q i| + 3 * ∑ i ∈ range k, (Φ i - Φ (i + 1)) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 3 * ∑ i ∈ range k, |q (i + 1) - q i| := by
        rw [htel, hΦ0]; linarith [hΦ k]

/-! ### A Chernoff bound for Poisson variables -/

section Poisson

open Real

/-- The moment generating function of the Poisson law, as a sum. -/
lemma poisson_mgf_hasSum (r : ℝ≥0) (θ : ℝ) :
    HasSum (fun n : ℕ => (exp (-r) * r ^ n / n !) • exp (θ * n)) (exp (r * (exp θ - 1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp θ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (exp (-r))
  convert h2 using 1
  · funext n
    rw [smul_eq_mul, mul_pow, ← Real.exp_natCast_mul, mul_comm (n : ℝ) θ]; ring
  · rw [← Real.exp_add]; ring_nf

lemma integrable_poisson_exp (r : ℝ≥0) (θ : ℝ) :
    MeasureTheory.Integrable (fun n : ℕ => exp (θ * n)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have := (poisson_mgf_hasSum r θ).summable
  refine this.congr fun n => ?_
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

lemma integral_poisson_exp (r : ℝ≥0) (θ : ℝ) :
    ∫ n, exp (θ * (n : ℕ)) ∂(poissonMeasure r) = exp (r * (exp θ - 1)) :=
  (hasSum_integral_poissonMeasure (integrable_poisson_exp r θ)).unique (poisson_mgf_hasSum r θ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chernoff: P(m ≤ X) ≤ exp(-θ m + r(e^θ - 1)) for a Poisson(r) variable and θ ≥ 0. -/
lemma poisson_chernoff {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P)
    {θ : ℝ} (hθ : 0 ≤ θ) (m : ℝ) :
    P.real {ω | m ≤ (X ω : ℝ)} ≤ exp (-θ * m + r * (exp θ - 1)) := by
  have hmeas : Measurable fun n : ℕ => exp (θ * n) := measurable_from_nat
  have hint : Integrable (fun ω => exp (θ * (X ω : ℝ))) P := by
    have := (integrable_poisson_exp r θ)
    rw [← hX.map_eq] at this
    exact this.comp_aemeasurable hX.aemeasurable
  have hmgf : mgf (fun ω => (X ω : ℝ)) P θ = exp (r * (exp θ - 1)) := by
    rw [mgf, ← integral_poisson_exp r θ, ← hX.map_eq,
      integral_map hX.aemeasurable hmeas.aestronglyMeasurable]
  have := measure_ge_le_exp_mul_mgf (X := fun ω => (X ω : ℝ)) m hθ hint
  rw [hmgf, ← exp_add] at this
  exact this

/-- The tail at r + x with θ = 1/√r (r ≥ 1): P(r + x ≤ X) ≤ e · exp(-x/√r). -/
lemma poisson_tail {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P)
    (hr : 1 ≤ (r : ℝ)) (x : ℝ) :
    P.real {ω | r + x ≤ (X ω : ℝ)} ≤ exp 1 * exp (-x / sqrt r) := by
  set θ := 1 / sqrt (r : ℝ)
  have hs : 1 ≤ sqrt (r : ℝ) := by rw [show (1:ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hr
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
  refine (poisson_chernoff hX hθ0 _).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  -- e^θ - 1 ≤ θ + θ² for 0 ≤ θ ≤ 1, and r θ² = 1
  have hq : exp θ ≤ 1 + θ + θ ^ 2 := by
    have := Real.exp_bound' (x := θ) hθ0 hθ1 (n := 2) (by norm_num)
    have h2 : (∑ i ∈ range 2, θ ^ i / (i ! : ℝ)) = 1 + θ := by
      simp [Finset.sum_range_succ]
    rw [h2] at this
    have : θ ^ 2 * (2 + 1) / ((2 ! : ℕ) * 2) ≤ θ ^ 2 := by
      norm_num; nlinarith [sq_nonneg θ]
    linarith
  have hrθ : (r : ℝ) * θ ^ 2 = 1 := by
    simp only [θ, div_pow, one_pow, sq_sqrt (show (0:ℝ) ≤ r by positivity)]
    field_simp
  have hxθ : -x / sqrt (r : ℝ) = -θ * x := by simp only [θ]; ring
  rw [hxθ]
  nlinarith [mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ r by positivity)]

end Poisson

/-! ### The pathwise arithmetic of E:power-edge-both -/

/-- From the long path and the two list bounds: E:power-edge-both. -/
lemma path_bounds {b z : ℕ → ℝ} {k : ℕ} {L ε C₀ : ℝ} (hL : 0 < L) (hε : ε ≤ 1)
    (hlong : -(ε * k) ≤ ∑ j ∈ range k, (b j + L * z j))
    (hb : ∑ j ∈ range k, max (b j) 0 ≤ C₀ * k)
    (hz : L * ∑ j ∈ range k, max (z j) 0 ≤ ε * k) :
    -(2 * ε * k) ≤ ∑ j ∈ range k, b j ∧
    ∑ j ∈ range k, max (-b j) 0 ≤ (C₀ + 2) * k ∧
    ∑ j ∈ range k, |z j| ≤ (C₀ + 3) * k / L := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hzle : ∑ j ∈ range k, z j ≤ ∑ j ∈ range k, max (z j) 0 :=
    Finset.sum_le_sum fun j _ => le_max_left _ _
  have hble : ∑ j ∈ range k, b j ≤ ∑ j ∈ range k, max (b j) 0 :=
    Finset.sum_le_sum fun j _ => le_max_left _ _
  have hsplit : ∑ j ∈ range k, (b j + L * z j) = ∑ j ∈ range k, b j + L * ∑ j ∈ range k, z j := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hlong
  have h1 : -(2 * ε * k) ≤ ∑ j ∈ range k, b j := by nlinarith
  refine ⟨h1, ?_, ?_⟩
  · have e : ∑ j ∈ range k, max (-b j) 0 = ∑ j ∈ range k, max (b j) 0 - ∑ j ∈ range k, b j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rcases le_total 0 (b j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [e]; nlinarith
  · have e : ∑ j ∈ range k, |z j| = 2 * ∑ j ∈ range k, max (z j) 0 - ∑ j ∈ range k, z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rcases le_total 0 (z j) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
    rw [e, le_div_iff₀ hL]
    have hz' : L * ∑ j ∈ range k, z j ≥ -(ε * k) - C₀ * k := by linarith
    nlinarith

/-- Markov for counts: at most S/C of the terms fall below -C when the negative parts sum to S. -/
lemma count_below_le {b : ℕ → ℝ} {k : ℕ} {C : ℝ} :
    (((range k).filter fun j => b j < -C).card : ℝ) * C ≤ ∑ j ∈ range k, max (-b j) 0 := by
  calc (((range k).filter fun j => b j < -C).card : ℝ) * C
      = ∑ j ∈ (range k).filter (fun j => b j < -C), C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ (range k).filter (fun j => b j < -C), max (-b j) 0 :=
        Finset.sum_le_sum fun j hj => by
          have := (mem_filter.mp hj).2; exact le_max_of_le_left (by linarith)
    _ ≤ ∑ j ∈ range k, max (-b j) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => le_max_right _ _

/-! ### The sizes against M_r -/

section Sizes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- For 1 ≤ t ≤ T, the p-norms of X_t and Y_t are at most M_t = K(T) t^a. -/
lemma pnorm_le_Mr (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) {T t : ℝ} (h1 : 1 ≤ t)
    (htT : t ≤ T) :
    pnorm P (Xr N B (velocity P N (marks ∘ B) 0) t.toNNReal) ≤
        Mr P N B (velocity P N (marks ∘ B) 0) T t ∧
      pnorm P (Yr N B (velocity P N (marks ∘ B) 0) t.toNNReal) ≤
        Mr P N B (velocity P N (marks ∘ B) 0) T t := by
  set v := velocity P N (marks ∘ B) 0
  have hmem : sizeAt P N B v t ≤ Kh P N B v T :=
    (le_csSup (size_bdd hc hα T) ⟨t, ⟨h1, htT⟩, rfl⟩).trans (le_max_right _ _)
  have ht0 : 0 < t := by linarith
  have hpos : 0 < t ^ ae := Real.rpow_pos_of_pos ht0 _
  have hm : max (pnorm P (Xr N B v t.toNNReal)) (pnorm P (Yr N B v t.toNNReal)) ≤
      Mr P N B v T t := by
    have e : max (pnorm P (Xr N B v t.toNNReal)) (pnorm P (Yr N B v t.toNNReal)) =
        sizeAt P N B v t * t ^ ae := by
      simp only [sizeAt]
      rw [mul_comm (t ^ (-ae)), mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero,
        mul_one]
    rw [e, Mr]
    exact mul_le_mul_of_nonneg_right hmem hpos.le
  exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩

omit [IsProbabilityMeasure P] in
/-- A p-norm bound as a bound on the p-th moment. -/
lemma moment_le_of_pnorm_le {X : Ω → ℝ} {M : ℝ} (h : pnorm P X ≤ M) :
    ∫ ω, |X ω| ^ pe ∂P ≤ M ^ pe := by
  have hI : 0 ≤ ∫ ω, |X ω| ^ pe ∂P := integral_nonneg fun ω => by positivity
  have h0 : 0 ≤ pnorm P X := Real.rpow_nonneg hI _
  have e : (pnorm P X) ^ pe = ∫ ω, |X ω| ^ pe ∂P := by
    simp only [pnorm, one_div]
    exact Real.rpow_inv_natCast_pow hI (by norm_num [pe])
  rw [← e]
  exact pow_le_pow_left₀ h0 h pe

end Sizes

end TetrominoDeposition.Cell.Edge
