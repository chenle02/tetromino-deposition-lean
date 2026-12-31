/-
Le Chen. E:power-random-mean on the positive side: for a slope limit ν with spatial average A,
E max_{0≤j≤m} |P j − A j| = o(m). Integrate the block bound (`posMax_le`): the blocks are
stationary under the pinned shifts (I2) and A is invariant (I5), so E Σ|Y_b| = N E|P k − A k|
= N k o(1) as k → ∞, and E Σ (W_b − c)⁺ = N E (W₀ − c)⁺ with c = εm. Book, Chapter 14 (I6).
-/
module

public import TetrominoDeposition.Speed.RandomMeanBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma A_shift (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (n : ℕ) : ∀ᵐ P ∂ν, A (repin (shift (n:ℤ) P)) = A P := by
  filter_upwards [iterate_invariant (shiftMap_preserving hl) hinv n, hl.2.1] with P h hP0
  have e : repin P = P := funext fun j => by simp [repin, hP0]
  have h' : A (shiftMap^[n] (repin P)) = A P := by rw [e]; exact h
  rwa [iterate_repin] at h'

lemma stationary_functional (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ}
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A) {Φ : Profile ℝ → ℝ → ℝ}
    (hΦ : AEStronglyMeasurable (fun P => Φ P (A P)) ν) (n : ℕ) :
    ∫ P, Φ (repin (shift (n:ℤ) P)) (A P) ∂ν = ∫ P, Φ P (A P) ∂ν := by
  rw [← integral_comp_preserving (shiftBy_preserving hl n) hΦ]
  refine integral_congr_ae ?_
  filter_upwards [A_shift hl hinv n] with P hP
  rw [hP]

lemma blockInc_shift (a : ℝ) (k b : ℕ) (P : Profile ℝ) :
    blockInc a k 0 (repin (shift ((b * k : ℕ) : ℤ) P)) = blockInc a k b P := by
  simp only [blockInc, repin, shift]
  push_cast
  ring_nf

lemma grad_repin_shift (n : ℤ) (P : Profile ℝ) (i : ℤ) :
    grad (repin (shift n P)) i = grad P (i + n) := by
  simp only [grad, repin, shift]
  ring_nf

lemma blockVar_shift (a : ℝ) (k b : ℕ) (P : Profile ℝ) :
    blockVar a k 0 (repin (shift ((b * k : ℕ) : ℤ) P)) = blockVar a k b P := by
  simp only [blockVar]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grad_repin_shift]
  congr 2
  push_cast
  ring

/-- The positive side of E:power-random-mean. -/
theorem posMax_tendsto (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (∫ P, posMax (A P) m P ∂ν) / m) atTop (𝓝 0) := by
  haveI := hl.1
  have hco := slope_coord_integrable hl
  have hgr (i : ℤ) := (slope_grad hl i).1
  have iY (k b : ℕ) : Integrable (fun P => |blockInc (A P) k b P|) ν :=
    (((hco _).sub (hco _)).sub (hA.mul_const _)).abs
  have iW (k b : ℕ) : Integrable (fun P => blockVar (A P) k b P) ν :=
    (integrable_finsetSum _ fun i _ => (hgr _).abs).add (hA.abs.const_mul _)
  have hmax : Continuous (fun x : ℝ => max 0 x) := continuous_const.max continuous_id
  have iV (k b : ℕ) (c : ℝ) : Integrable (fun P => max 0 (blockVar (A P) k b P - c)) ν :=
    Integrable.mono' (g := fun P => |blockVar (A P) k b P| + |c|)
      ((iW k b).abs.add (integrable_const |c|))
      (hmax.comp_aestronglyMeasurable ((iW k b).sub (integrable_const c)).aestronglyMeasurable)
      (Eventually.of_forall fun P => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        refine max_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
        have := le_abs_self (blockVar (A P) k b P)
        have := neg_le_abs c
        linarith)
  -- stationarity of the blocks
  have sY (k b : ℕ) : ∫ P, |blockInc (A P) k b P| ∂ν = ∫ P, |blockInc (A P) k 0 P| ∂ν := by
    have := stationary_functional hl hinv (Φ := fun Q a => |blockInc a k 0 Q|)
      (iY k 0).aestronglyMeasurable (b * k)
    simp only [blockInc_shift] at this
    exact this
  have sV (k b : ℕ) (c : ℝ) : ∫ P, max 0 (blockVar (A P) k b P - c) ∂ν =
      ∫ P, max 0 (blockVar (A P) k 0 P - c) ∂ν := by
    have := stationary_functional hl hinv (Φ := fun Q a => max 0 (blockVar a k 0 Q - c))
      (iV k 0 c).aestronglyMeasurable (b * k)
    simp only [blockVar_shift] at this
    exact this
  -- the integrated bound
  have hbound (k : ℕ) (hk : 0 < k) (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      ∫ P, posMax (A P) m P ∂ν ≤ (m / k + 1 : ℕ) * ∫ P, |blockInc (A P) k 0 P| ∂ν + c +
        (m / k + 1 : ℕ) * ∫ P, max 0 (blockVar (A P) k 0 P - c) ∂ν := by
    have i1 : Integrable (fun P => ∑ b ∈ Finset.range (m / k + 1), |blockInc (A P) k b P|) ν :=
      integrable_finsetSum _ fun b _ => iY k b
    have i3 : Integrable
        (fun P => ∑ b ∈ Finset.range (m / k + 1), max 0 (blockVar (A P) k b P - c)) ν :=
      integrable_finsetSum _ fun b _ => iV k b c
    have hle := integral_mono_of_nonneg
      (g := fun P => (∑ b ∈ Finset.range (m / k + 1), |blockInc (A P) k b P|) + c +
        ∑ b ∈ Finset.range (m / k + 1), max 0 (blockVar (A P) k b P - c))
      (Eventually.of_forall fun P => (abs_nonneg _).trans
        (Finset.le_sup' (fun j : ℕ => |P j - A P * j|) (Finset.mem_range.2 (Nat.succ_pos m))))
      ((i1.add (integrable_const c)).add i3)
      (by filter_upwards [hl.2.1] with P hP0 using posMax_le (A P) hk m hc P hP0)
    refine hle.trans_eq ?_
    rw [integral_add (f := fun P => (∑ b ∈ Finset.range (m / k + 1), |blockInc (A P) k b P|) + c)
      (i1.add (integrable_const c)) i3, integral_add i1 (integrable_const c),
      integral_finsetSum _ fun b _ => iY k b, integral_finsetSum _ fun b _ => iV k b c]
    simp only [sY k, sV k _ c, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- the limit
  have hnn (m : ℕ) : 0 ≤ (∫ P, posMax (A P) m P ∂ν) / m :=
    div_nonneg (integral_nonneg fun P => (abs_nonneg _).trans
      (Finset.le_sup' (fun j : ℕ => |P j - A P * j|) (Finset.mem_range.2 (Nat.succ_pos m))))
      (Nat.cast_nonneg m)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m => ha.trans_le (hnn m),
    fun δ hδ => ?_⟩
  -- choose k with E|P k - A k| ≤ (δ/4) k
  obtain ⟨k, hkδ, hk1⟩ := ((hfwd.eventually (gt_mem_nhds (show (0:ℝ) < δ/8 by positivity))).and
    (eventually_ge_atTop 1)).exists
  have hk : 0 < k := hk1
  have heY : ∫ P, |blockInc (A P) k 0 P| ∂ν ≤ δ / 8 * k := by
    have e : ∫ P, |blockInc (A P) k 0 P| ∂ν = k * ∫ P, |(k:ℝ)⁻¹ * (P k - P 0) - A P| ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hl.2.1] with P hP0
      have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      have hkp : (0:ℝ) < k := Nat.cast_pos.2 hk
      show |P (((0+1)*k : ℕ) : ℤ) - P ((0*k : ℕ) : ℤ) - A P * k| =
        k * |(k:ℝ)⁻¹ * (P k - P 0) - A P|
      simp only [zero_add, one_mul, zero_mul, Nat.cast_zero, hP0, sub_zero]
      rw [show P k - A P * k = (k:ℝ) * ((k:ℝ)⁻¹ * P k - A P) by field_simp, abs_mul,
        abs_of_pos hkp]
    rw [e, mul_comm (δ / 8)]
    exact mul_le_mul_of_nonneg_left hkδ.le (Nat.cast_nonneg k)
  -- the tail term at level c = δ m / 4
  have hV0 : Tendsto (fun m : ℕ => ∫ P, max 0 (blockVar (A P) k 0 P - δ / 4 * m) ∂ν) atTop
      (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun m : ℕ => fun P => max 0 (blockVar (A P) k 0 P - δ / 4 * m))
      (f := fun _ => (0:ℝ)) (fun P => |blockVar (A P) k 0 P|)
      (fun m => (iV k 0 _).aestronglyMeasurable) (iW k 0).abs
      (fun m => Eventually.of_forall fun P => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        refine max_le (abs_nonneg _) ?_
        have := le_abs_self (blockVar (A P) k 0 P)
        have : 0 ≤ δ / 4 * m := by positivity
        linarith)
      (Eventually.of_forall fun P => tendsto_nhds_of_eventually_eq (by
        obtain ⟨N, hN⟩ := exists_nat_gt (blockVar (A P) k 0 P / (δ / 4))
        filter_upwards [eventually_ge_atTop N] with m hm
        have h1 : blockVar (A P) k 0 P < δ / 4 * m := by
          rw [div_lt_iff₀ (by positivity)] at hN
          have : (N:ℝ) ≤ m := Nat.cast_le.2 hm
          nlinarith
        exact max_eq_left (by linarith)))
    simpa only [integral_zero] using h
  filter_upwards [hV0.eventually (gt_mem_nhds (show (0:ℝ) < δ/8 by positivity)),
    eventually_ge_atTop (max k 1)] with m hV hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hmk : (k:ℝ) ≤ m := by exact_mod_cast le_of_max_le_left hm
  have hm0 : (0:ℝ) < m := by linarith
  have hN : ((m / k + 1 : ℕ) : ℝ) ≤ m / k + 1 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := m) (n := k)
    linarith
  have hN2 : ((m / k + 1 : ℕ) : ℝ) ≤ 2 * m := by
    have : (m:ℝ) / k ≤ m := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk1)
    linarith
  have hb := hbound k hk m (δ / 4 * m) (by positivity)
  have hkpos : (0:ℝ) < k := Nat.cast_pos.2 hk
  have t1 : ((m / k + 1 : ℕ) : ℝ) * ∫ P, |blockInc (A P) k 0 P| ∂ν ≤ δ / 8 * (m + k) := by
    calc _ ≤ ((m:ℝ) / k + 1) * (δ / 8 * k) :=
          mul_le_mul hN heY (integral_nonneg fun _ => abs_nonneg _) (by positivity)
      _ = δ / 8 * (m + k) := by field_simp
  have t3 : ((m / k + 1 : ℕ) : ℝ) * ∫ P, max 0 (blockVar (A P) k 0 P - δ / 4 * m) ∂ν ≤
      2 * m * (δ / 8) :=
    mul_le_mul hN2 hV.le (integral_nonneg fun _ => le_max_left _ _) (by positivity)
  have t4 : δ / 8 * k ≤ δ / 8 * m := mul_le_mul_of_nonneg_left hmk (by positivity)
  rw [div_lt_iff₀ hm0]
  nlinarith

end TetrominoDeposition.Speed
