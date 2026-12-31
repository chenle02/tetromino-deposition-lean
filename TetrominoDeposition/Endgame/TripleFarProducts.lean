/-
Le Chen. The covariance error when a small change occurs inside the square. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFarLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Far

variable {Ω : Type} [MeasurableSpace Ω] {x y g : Ω → ℝ}

section Fixed

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pay for the difference and the sum separately using their fourth moments. -/
lemma square_variance (a : ℝ) (hx : MemLp (fun s => x s ^ 2) 2 μ)
    (hy : MemLp (fun s => y s ^ 2) 2 μ)
    (hd : Integrable (fun s => |x s - y s| ^ 4) μ)
    (hs : Integrable (fun s => |x s + y s| ^ 4) μ) :
    a ^ 2 * variance (fun s => x s ^ 2 - y s ^ 2) μ ≤
      a ^ 4 * (∫ s, |x s - y s| ^ 4 ∂μ) + ∫ s, |x s + y s| ^ 4 ∂μ := by
  have h : MemLp (fun s => x s ^ 2 - y s ^ 2) 2 μ := hx.sub hy
  refine (mul_le_mul_of_nonneg_left (variance_le_expectation_sq h.aestronglyMeasurable)
    (sq_nonneg a)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hd.const_mul _) hs]
  apply integral_mono (h.integrable_sq.const_mul _) ((hd.const_mul _).add hs)
  intro s
  have hf (u : ℝ) : |u| ^ 4 = u ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  simp only [Pi.add_apply, hf]
  linarith only [sq_nonneg ((a * (x s - y s)) ^ 2 - (x s + y s) ^ 2),
    sq_nonneg (a * (x s ^ 2 - y s ^ 2))]

lemma square_error_bound {a : ℝ} (ha : 0 ≤ a)
    (hx : MemLp (fun s => x s ^ 2) 2 μ) (hy : MemLp (fun s => y s ^ 2) 2 μ)
    (hg : MemLp g 2 μ) (hd : Integrable (fun s => |x s - y s| ^ 4) μ)
    (hs : Integrable (fun s => |x s + y s| ^ 4) μ) :
    a * |covariance g (fun s => x s ^ 2) μ - covariance g (fun s => y s ^ 2) μ| ≤
      a ^ 4 * (∫ s, |x s - y s| ^ 4 ∂μ) + (∫ s, |x s + y s| ^ 4 ∂μ) + variance g μ := by
  have h := weighted_error hx (hx.sub hy) hg ha
  simp only [Pi.sub_apply, sub_sub_cancel] at h
  rw [covariance_comm g, covariance_comm g]
  exact h.trans (add_le_add_left (square_variance a hx hy hd hs) _)

end Fixed

variable {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {u : ℕ → ℝ}

lemma second (hf : Growth μ u x) : ∀ᶠ n : ℕ in atTop, MemLp x 2 (μ n) := by
  obtain ⟨_, _, h⟩ := hf.2 2 (by decide)
  exact h.mono fun _ hn => (second_variance hf.1 hn).1

lemma fourth (hf : Growth μ u x) :
    ∀ᶠ n : ℕ in atTop, MemLp (fun s => x s ^ 2) 2 (μ n) := by
  obtain ⟨_, _, h⟩ := hf.2 4 (by decide)
  exact h.mono fun _ hn => (fourth_variance hf.1 hn).1

/-- The sum has ordinary polynomial growth. The difference can absorb
both that loss of powers and any inverse power requested in the output. -/
lemma square_error {b : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (hs : Doubling.Scale b)
    (hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ))
    (hg : Growth μ (size b ε) g) (hx : Growth μ (size b ε) x) (hy : Growth μ (size b ε) y)
    (hd : ∀ L : ℝ, 0 < L → Growth μ (fun n => (n : ℝ) ^ (-L)) (fun s => x s - y s)) :
    Doubling.Negligible (fun n =>
      covariance g (fun s => x s ^ 2) (μ n) - covariance g (fun s => y s ^ 2) (μ n)) := by
  intro M hM
  let k := (ε / 2 + 1) * 4
  let L := M + k
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := add_pos hM hk
  obtain ⟨A, hA, ha⟩ := (hd L hL).2 4 (by decide)
  obtain ⟨B, hB, hb⟩ := (hx.add hy).2 4 (by decide)
  obtain ⟨C, hC, hc⟩ := hg.2 2 (by decide)
  obtain ⟨_, _, hsize⟩ := hs
  refine ⟨A + B + C, by positivity, ?_⟩
  filter_upwards [ha, hb, hc, hsize, hn, fourth hx, fourth hy] with n ha hb hc ht hn hx hy
  have h₁ : (1 : ℝ) ≤ n := ht.1.trans hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le h₁
  have hpow : 0 < (n : ℝ) ^ L := Real.rpow_pos_of_pos hp _
  have h₀ : 1 ≤ size b ε n := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h₁ (half_pos he).le) ht.1
  have h₂ : size b ε n ^ 2 ≤ (n : ℝ) ^ k :=
    (pow_le_pow_right₀ h₀ (show 2 ≤ 4 by decide)).trans (size_fourth ht.1 hn)
  have hv := second_variance hg.1 hc
  have hsmall : ((n : ℝ) ^ L) ^ 4 * (∫ s, |x s - y s| ^ 4 ∂μ n) ≤ A := by
    refine (mul_le_mul_of_nonneg_left ha.2 (by positivity)).trans ?_
    rw [Real.rpow_neg hp.le]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ hpow).mp
  refine (square_error_bound hpow.le hx hy hv.1 ha.1 hb.1).trans ?_
  calc
    _ ≤ A + B * (n : ℝ) ^ k + C * (n : ℝ) ^ k :=
      add_le_add (add_le_add hsmall
        (hb.2.trans (mul_le_mul_of_nonneg_left (size_fourth ht.1 hn) hB.le)))
        (hv.2.trans (mul_le_mul_of_nonneg_left h₂ hC.le))
    _ ≤ (A + B + C) * (n : ℝ) ^ k := by
      rw [add_mul, add_mul]
      gcongr
      exact le_mul_of_one_le_right hA.le (Real.one_le_rpow h₁ hk.le)
    _ = (n : ℝ) ^ L * ((A + B + C) * (n : ℝ) ^ (-M)) := by
      rw [mul_left_comm, ← Real.rpow_add hp, show L + -M = k by unfold L; ring]

end TetrominoDeposition.Endgame.Triple.Far
