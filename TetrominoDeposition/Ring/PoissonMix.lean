/-
Le Chen. Averaging an asymptotic linear estimate over the Poisson count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PoissonMoments
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

variable {v : ℕ → ℝ} {γ : ℝ}

/-- Absorb the finitely many early errors in a constant, including the
error at count zero. -/
private lemma mix_envelope (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 γ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, |v n - γ * n| ≤ C + δ * n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hv δ hδ).and (eventually_gt_atTop (0 : ℕ)))
  let C := ∑ n ∈ Finset.range m, |v n - γ * n|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, fun n => ?_⟩
  by_cases hn : m ≤ n
  · obtain ⟨ht, hp⟩ := hm n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hp
    have he : v n / n - γ = (v n - γ * n) / n := by
      rw [sub_div, mul_div_cancel_right₀ _ hn'.ne']
    rw [Real.dist_eq, he, abs_div, abs_of_nonneg hn'.le] at ht
    exact ((div_lt_iff₀ hn').mp ht).le.trans (le_add_of_nonneg_left hc)
  · have hb : |v n - γ * n| ≤ C :=
      Finset.single_le_sum (f := fun k => |v k - γ * k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact hb.trans (le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The envelope itself gives integrability of the residual. -/
private lemma mix_error {K : Ω → ℕ} {r : Time} {C δ : ℝ}
    (hm : Measurable K) (hl : HasLaw K (poissonMeasure r) P)
    (he : ∀ n : ℕ, |v n - γ * n| ≤ C + δ * n) :
    |(∫ ω, v (K ω) ∂P) - γ * r| ≤ C + δ * r := by
  have hk := (poisson_memLp hm hl).integrable one_le_two
  have hb : Integrable (fun ω => C + δ * (K ω : ℝ)) P :=
    (integrable_const C).add (hk.const_mul δ)
  have hd : Integrable (fun ω => v (K ω) - γ * (K ω : ℝ)) P := by
    have md := (measurable_of_countable (fun n : ℕ => v n - γ * n)).comp hm
    refine hb.mono' md.aestronglyMeasurable ?_
    filter_upwards with ω
    simpa only [Real.norm_eq_abs, Function.comp_apply] using he (K ω)
  have ha : (∫ ω, v (K ω) ∂P) =
      (∫ ω, v (K ω) - γ * (K ω : ℝ) ∂P) + γ * r := by
    simpa only [sub_add_cancel, integral_const_mul, poisson_mean hm hl] using
      integral_add hd (hk.const_mul γ)
  rw [ha, add_sub_cancel_right]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono hd.abs hb (fun ω => he (K ω))).trans_eq ?_)
  rw [integral_add (integrable_const C) (hk.const_mul δ), integral_const,
    probReal_univ, one_smul, integral_const_mul, poisson_mean hm hl]

lemma poisson_mix_limit {L : ℕ} [NeZero L] {N : Time → Ω → ℕ}
    (hm : ∀ t, Measurable (N t)) (hl : ∀ t, HasLaw (N t) (poissonMeasure (L*t)) P)
    (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 γ)) :
    Tendsto (fun t : Time => (∫ ω, v (N t ω) ∂P) / (t : ℝ))
      atTop (𝓝 ((L : ℝ) * γ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let δ := ε / 2 / (L : ℝ)
  obtain ⟨C, he⟩ := mix_envelope hv (show 0 < δ from div_pos (half_pos hε) hL)
  have hd : δ * L = ε / 2 := div_mul_cancel₀ _ hL.ne'
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [(ht.const_div_atTop C).eventually (gt_mem_nhds (half_pos hε)),
    ht.eventually (eventually_gt_atTop (0 : ℝ))] with t hc hp
  change C / (t : ℝ) < ε / 2 at hc
  change 0 < (t : ℝ) at hp
  have hb := mix_error (hm t) (hl t) he
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hb
  have ha (x : ℝ) : x / (t : ℝ) - (L : ℝ) * γ =
      (x - γ * ((L : ℝ) * t)) / (t : ℝ) := by
    rw [sub_div, ← mul_assoc γ, mul_div_cancel_right₀ _ hp.ne', mul_comm γ]
  rw [Real.dist_eq, ha, abs_div, abs_of_nonneg hp.le]
  refine (div_le_div_of_nonneg_right hb hp.le).trans_lt ?_
  rw [add_div, ← mul_assoc δ, mul_div_cancel_right₀ _ hp.ne', hd]
  linarith only [hc]

end TetrominoDeposition.Ring
