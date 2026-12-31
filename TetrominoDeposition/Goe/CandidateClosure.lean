/-
Le Chen. T:goe-flat, step 9: the composition of the limit field at all sites at
once, and the candidate field. Book, L:goe-compact, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
import TetrominoDeposition.Goe.CandidateParts
import TetrominoDeposition.Goe.CandidateCompose
import TetrominoDeposition.Goe.CandidateStrip
import TetrominoDeposition.Goe.CandidateSymmetry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {v : ℝ → ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- The field at two fixed times is continuous in the sites. -/
lemma sites_continuous {k : Field}
    (cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => k p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1}) {s t : ℝ} (h : s < t) : Continuous fun p : ℝ × ℝ => k s p.1 t p.2 :=
  cont.comp_continuous (f := fun p : ℝ × ℝ => ((s, p.1), t, p.2)) (by fun_prop) fun _ => h

/-- Almost surely the field falls quadratically, with one end in a given interval. -/
theorem field_decay (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop)
    (H : LatticeLimit μ N A (v 0) n P K) (mK : Measurable K)
    (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0)
    (cont : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1}) {s t : ℝ} (hst : s < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ᵐ ω ∂P, ∀ z : ℝ, ∃ (D : ℝ) (U : Set ℝ), IsOpen U ∧ z ∈ U ∧
      ∀ x y : ℝ, x ∈ U ∨ y ∈ U → K ω s x t y ≤ D - b * (y - x) ^ 2 := by
  obtain ⟨c, C, k, hc, hC, key⟩ := field_strip hα hv hm hl H cont
  have hh : 0 < t - s := sub_pos.2 hst
  set h := t - s with hhd
  set d := h ^ (2 / 3 : ℝ) with hd
  have d0 : 0 < d := Real.rpow_pos_of_pos hh _
  refine ⟨c / h, div_pos hc hh, ?_⟩
  have one (a : ℚ) : ∀ᵐ ω ∂P, ∃ u : ℕ, ∀ x y : ℚ,
      ((x : ℝ) ∈ Icc (a : ℝ) (a + d) ∨ (y : ℝ) ∈ Icc (a : ℝ) (a + d)) →
        K ω s x t y ≤ -(c * (((y : ℝ) - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k := by
    let V (u : ℕ) : Set Field := {f | ∀ x y : ℚ,
      ((x : ℝ) ∈ Icc (a : ℝ) (a + d) ∨ (y : ℝ) ∈ Icc (a : ℝ) (a + d)) →
        f 0 x h y ≤ -(c * (((y : ℝ) - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k}
    have mV (u : ℕ) : MeasurableSet (V u) := by
      have : V u = ⋂ (x : ℚ) (y : ℚ)
          (_ : (x : ℝ) ∈ Icc (a : ℝ) (a + d) ∨ (y : ℝ) ∈ Icc (a : ℝ) (a + d)),
          {f : Field | f 0 x h y ≤
            -(c * (((y : ℝ) - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k} := by
        ext f; simp [V]
      rw [this]
      exact .iInter fun x => .iInter fun y => .iInter fun _ =>
        measurableSet_le (value_measurable ![0, x, h, y]) measurable_const
    let K' : Ω → Field := fun ω s' x t' y => K ω (s' + s) (x + 0) (t' + s) (y + 0)
    have id : IdentDistrib K' K P P := field_translation hα hm hl H mK off s 0
    have small (u : ℕ) (hu : 1 ≤ u) :
        P (K' ⁻¹' (V u)ᶜ) ≤ ENNReal.ofReal (C * Real.exp (-(u : ℝ))) := by
      rw [id.measure_mem_eq (mV u).compl]
      refine le_trans (measure_mono ?_) (key h a u hh (by exact_mod_cast hu))
      intro ω hω hn
      exact hω fun x y hxy => (hn x y hxy).2
    have l : Tendsto (fun u : ℕ => ENNReal.ofReal (C * Real.exp (-(u : ℝ)))) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
      rw [mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    rw [ae_iff]
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto l ((eventually_ge_atTop 1).mono fun u hu =>
      le_trans (measure_mono ?_) (small u hu)))
    intro ω hω hn
    refine hω ⟨u, fun x y hxy => ?_⟩
    have := hn x y hxy
    change K ω (0 + s) (x + 0) (h + s) (y + 0) ≤ _ at this
    rwa [zero_add, add_zero, add_zero, hhd, sub_add_cancel] at this
  filter_upwards [ae_all_iff.2 one] with ω hω z
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show z - d < z by linarith)
  obtain ⟨u, hu⟩ := hω a
  refine ⟨C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k, Ioo a (a + d), isOpen_Ioo, ⟨a2, by linarith⟩,
    fun x y hxy => ?_⟩
  by_contra bad
  have cK := sites_continuous (cont ω) hst
  let W : Set (ℝ × ℝ) := (Prod.fst ⁻¹' Ioo (a : ℝ) (a + d) ∪ Prod.snd ⁻¹' Ioo (a : ℝ) (a + d)) ∩
    {p | C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k - c / h * (p.2 - p.1) ^ 2 < K ω s p.1 t p.2}
  have oW : IsOpen W := ((isOpen_Ioo.preimage continuous_fst).union
    (isOpen_Ioo.preimage continuous_snd)).inter (isOpen_lt (by fun_prop) cK)
  obtain ⟨⟨q₁, q₂⟩, hq, hq'⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap
    (Rat.denseRange_cast (𝕜 := ℝ)) |>.exists_mem_open oW ⟨(x, y), hxy, not_le.1 bad⟩
  have := hu q₁ q₂ (hq.imp (fun h => Ioo_subset_Icc_self h) fun h => Ioo_subset_Icc_self h)
  change _ < K ω s q₁ t q₂ at hq'
  change C * h ^ (1 / 3 : ℝ) * (u : ℝ) ^ k - c / h * ((q₂ : ℝ) - q₁) ^ 2 < _ at hq'
  rw [div_mul_eq_mul_div, ← mul_div_assoc] at *
  linarith

/-- **The composition.** Every limit of the rewards composes, with a maximizer, at all sites on
one event. -/
theorem field_composition (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop)
    (H : LatticeLimit μ N A (v 0) n P K) (mK : Measurable K)
    (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0)
    (cont : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1}) {s r t : ℝ} (h1 : s < r) (h2 : r < t) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ,
      IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y) := by
  obtain ⟨b₁, hb₁, dec₁⟩ := field_decay hα hv hm hl H mK off cont h1
  obtain ⟨b₂, hb₂, dec₂⟩ := field_decay hα hv hm hl H mK off cont h2
  have sup : ∀ᵐ ω ∂P, ∀ x w y : ℚ, K ω s x r w + K ω r w t y ≤ K ω s x t y :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun w => ae_all_iff.2 fun y =>
      field_super hα hm hl H h1 h2 x w y
  have spl : ∀ᵐ ω ∂P, ∀ (x y : ℚ) (B j : ℕ), ¬ (-(B : ℝ) < K ω s x t y ∧
      ∀ w, K ω s x r w + K ω r w t y + 1 / ((j : ℝ) + 1) < K ω s x t y) :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun B => ae_all_iff.2 fun j => by
      rw [ae_iff]
      simp only [not_not]
      exact field_attained_gap hα hv hm hl H h1 h2 x y B _ (by positivity)
  filter_upwards [dec₁, dec₂, sup, spl] with ω dec₁ dec₂ sup spl x y
  have cF := sites_continuous (cont ω) h1
  have cG := sites_continuous (cont ω) h2
  have cJ := sites_continuous (cont ω) (h1.trans h2)
  have upper (x w y : ℝ) : K ω s x r w + K ω r w t y ≤ K ω s x t y := by
    refine ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap
      (Rat.denseRange_cast (𝕜 := ℝ)))).induction_on
        (p := fun p : ℝ × ℝ × ℝ => K ω s p.1 r p.2.1 + K ω r p.2.1 t p.2.2 ≤ K ω s p.1 t p.2.2)
        (x, w, y) ?_ fun q => sup q.1 q.2.1 q.2.2
    exact isClosed_le ((cF.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)).add
      (cG.comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2)) (by fun_prop)))
      (cJ.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) (by fun_prop))
  refine ⟨?_, by rintro _ ⟨w, rfl⟩; exact upper x w y⟩
  -- almost maximizers at rational sites
  have almost (x y : ℚ) (j : ℕ) :
      ∃ w, K ω s x t y ≤ K ω s x r w + K ω r w t y + 1 / ((j : ℝ) + 1) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (-K ω s x t y)
    by_contra hn
    push Not at hn
    exact spl x y B j ⟨by linarith, hn⟩
  have near (z : ℝ) (j : ℕ) : ∃ q : ℚ, |z - q| < 1 / ((j : ℝ) + 1) :=
    exists_rat_near z (by positivity)
  choose p hp using near x
  choose q hq using near y
  choose w hw using fun j => almost (p j) (q j) j
  have o := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have conv {z : ℝ} {f : ℕ → ℚ} (hf : ∀ j, |z - f j| < 1 / ((j : ℝ) + 1)) :
      Tendsto (fun j => (f j : ℝ)) atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => ?_) o)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hf j).le
  have lp := conv hp
  have lq := conv hq
  have lJ : Tendsto (fun j => K ω s (p j) t (q j)) atTop (𝓝 (K ω s x t y)) :=
    (cJ.tendsto (x, y)).comp (lp.prodMk_nhds lq)
  -- they stay in a compact set
  obtain ⟨D₁, U₁, oU₁, xU, d₁⟩ := dec₁ x
  obtain ⟨D₂, U₂, oU₂, yU, d₂⟩ := dec₂ y
  set Q := (D₁ + D₂ + 2 - K ω s x t y) / b₁ with hQ
  have bdd : ∀ᶠ j in atTop, w j ∈ Icc (-(|x| + 2 + Q)) (|x| + 2 + Q) := by
    filter_upwards [lp.eventually_mem (oU₁.mem_nhds xU), lq.eventually_mem (oU₂.mem_nhds yU),
      lJ.eventually_const_lt (show K ω s x t y - 1 < K ω s x t y by linarith),
      lp.abs.eventually_lt_const (show |x| < |x| + 1 by linarith)] with j e₁ e₂ e₃ e₄
    have f₁ := d₁ (p j) (w j) (.inl e₁)
    have f₂ := d₂ (w j) (q j) (.inr e₂)
    have f₃ : 0 ≤ b₂ * ((q j : ℝ) - w j) ^ 2 := by positivity
    have f₄ : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have f₅ : (w j - p j) ^ 2 ≤ Q := by
      rw [hQ, le_div_iff₀ hb₁]
      linarith [hw j]
    have f₆ : |w j - p j| ≤ Q + 1 := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [sq_nonneg (w j - p j + 1), sq_nonneg (w j - p j)]
      · linarith [sq_nonneg (w j - p j - 1), sq_nonneg (w j - p j)]
    have f₇ := abs_sub_abs_le_abs_sub (w j) (p j)
    exact abs_le.1 (by linarith)
  obtain ⟨w', -, φ, hφ, lw⟩ := isCompact_Icc.tendsto_subseq' bdd.frequently
  refine ⟨w', le_antisymm (upper x w' y) ?_⟩
  have hφ := hφ.tendsto_atTop
  have lim : Tendsto (fun j => K ω s (p (φ j)) r (w (φ j)) + K ω r (w (φ j)) t (q (φ j)) +
      1 / ((φ j : ℝ) + 1)) atTop (𝓝 (K ω s x r w' + K ω r w' t y + 0)) :=
    (((cF.tendsto (x, w')).comp ((lp.comp hφ).prodMk_nhds lw)).add
      ((cG.tendsto (w', y)).comp (lw.prodMk_nhds (lq.comp hφ)))).add (o.comp hφ)
  rw [add_zero] at lim
  exact le_of_tendsto_of_tendsto' (lJ.comp hφ) lim fun j => hw (φ j)

/-- **The candidate field**, L:goe-compact. -/
theorem candidateTarget : CandidateTarget :=
  candidate_of_composition
    fun _ hα _ hv _ _ _ _ _ _ hm _ _ hl _ _ _ _ _ mK off cont H _ _ _ h1 h2 =>
    field_composition hα hv hm hl H mK off cont h1 h2

end TetrominoDeposition.Goe
