/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Join the maximizing
pieces and compare the mean overrun. Adapted from Cell.PhysicalExcess modules Normalize and
JoinProof.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {t : Time} {h k v₀ b C η : ℝ} {v : ℝ → ℝ}

/-- The mean is bounded by one at every age, without any limiting step. -/
lemma scaled_mean (hm : Clocks P N)
    (hv : Cell.velocity P N (fun _ => Upright.M) = v) (ht : 0 < (t:ℝ)) (hk : 0 < kappa v h) :
    (∫ ω, scaled N (v 0) h (kappa v h) t 0 ω ∂P) ≤ 1 := by
  have hu := mean_below_speed (bar_inputs hm) .output h 0 t
  unfold Cell.velocity at hv
  rw [hv] at hu
  unfold scaled
  rw [integral_div,integral_sub (fromZero_int (bar_inputs hm) .output h 0 t)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    div_le_iff₀ (mul_pos ht hk), kappa]
  linarith only [hu]

/-- Changing normalization can only decrease the absolute score. -/
lemma scaled_moment (hm : Clocks P N)
    (hb : 0 < h * b^2) (hle : h * b^2 ≤ (t:ℝ) * k) (hc : 0 < C)
    (hi : MemLp (tilted N v₀ h b t 0) 2 P)
    (h2 : (∫ ω, (tilted N v₀ h b t 0 ω)^2 ∂P) ≤ C^2) :
    let X := scaled N v₀ h k t 0
    MemLp X 2 P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C^2 ∧ -C ≤ ∫ ω, X ω ∂P := by
  intro X
  have ht := hb.trans_le hle
  have hdom (ω : Ω) : |X ω| ≤ |tilted N v₀ h b t 0 ω| := by
    dsimp only [X,scaled,tilted]
    rw [abs_div,abs_div,abs_of_pos ht,abs_of_pos hb]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hb hle
  have hx : MemLp X 2 P := hi.abs.mono' (scaled_int hm v₀ h k t 0).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,Pi.abs_apply] using hdom ω)
  have hsq : (∫ ω, X ω ^ 2 ∂P) ≤ C^2 := by
    refine le_trans (integral_mono hx.integrable_sq hi.integrable_sq fun ω => ?_) h2
    exact sq_le_sq.mpr (hdom ω)
  have hvar := variance_nonneg X P
  rw [variance_eq_sub hx, sub_nonneg] at hvar
  have hmean := (sq_le_sq.mp (hvar.trans hsq))
  rw [abs_of_pos hc] at hmean
  exact ⟨hx,hsq,(abs_le.mp hmean).1⟩

/-- Pay the small deterministic error due to the scale ratio only once. -/
lemma tilted_overrun (hm : Clocks P N) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : 0 < h * b ^ 2) (hle : h * b^2 ≤ (t:ℝ) * k)
    (hup : (t:ℝ) * k ≤ (1 + η) * (h * b ^ 2)) :
    (∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P) ≤
    2 * (∫ ω, max (scaled N v₀ h k t 0 ω - 1) 0 ∂P) + η := by
  let X := scaled N v₀ h k t 0
  let A := tilted N v₀ h b t 0
  have hi : Integrable (fun ω => max (X ω - 1) 0) P :=
    ((scaled_int hm v₀ h k t 0).sub (integrable_const 1)).sup (integrable_const 0)
  have hj : Integrable (fun ω => max (A ω - 1) 0) P :=
    ((tilted_int hm v₀ h b t 0).sub (integrable_const 1)).sup (integrable_const 0)
  have hc := hi.const_mul (2:ℝ)
  refine le_trans (integral_mono hj (hc.add (integrable_const η)) fun ω => ?_) ?_
  · let R := ((t:ℝ) * k) / (h * b^2)
    have hr : 1 ≤ R := (one_le_div hb).mpr hle
    have hr' : R ≤ 1 + η := (div_le_iff₀ hb).mpr hup
    have he : A ω = R * X ω := by
      have ht := hb.trans_le hle
      dsimp only [A,X,R,tilted,scaled]
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ ht.ne']
    change max (A ω - 1) 0 ≤ 2 * max (X ω - 1) 0 + η
    rw [he]
    have hm₀ := le_max_right (X ω - 1) 0
    have hm₁ := le_max_left (X ω - 1) 0
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ R by linarith),
        mul_le_mul_of_nonneg_right (show R ≤ 2 by linarith) hm₀,hr']
    · positivity
  · simp only [Pi.add_apply]
    rw [integral_add hc (integrable_const η), integral_const_mul,integral_const,
      probReal_univ,one_smul]

end

section

private lemma normalized_sum {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    {m : ℕ} (hn : 1 ≤ m) (v : ℝ) (A : Fin m → ℝ) {x : ℝ} (ha : ∑ i, A i ≤ x) :
    (m : ℝ)⁻¹ * (∑ i, (A i - s * v) / (s * k)) ≤
      (x - (m : ℝ) * s * v) / ((m : ℝ) * s * k) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hn)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_eq_div, div_div, ← mul_assoc _ s v,
    mul_comm (s * k), ← mul_assoc]
  exact div_le_div_of_nonneg_right (sub_le_sub ha le_rfl) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Concatenating m short optimal paths gives a lower bound by a sample
average. Only the difference of the means and its sampling error are lost. -/
lemma joined_overrun (hm : Clocks P N) {v₀ h k C : ℝ} {s t : Time} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hk : 0 < k) (hn : 1 ≤ m)
    (ht : (t : ℝ) = (m : ℝ) * (s : ℝ)) (hC : 0 < C)
    (hi : MemLp (scaled N v₀ h k s 0) 2 P)
    (h2 : (∫ ω, (scaled N v₀ h k s 0 ω)^2 ∂P) ≤ C^2)
    (hme : (∫ ω, scaled N v₀ h k s 0 ω ∂P) ≤ 1) :
    let X := scaled N v₀ h k t 0
    let Y := scaled N v₀ h k s 0
    let Δ := (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P
    0 ≤ Δ ∧ (∫ ω, max (X ω - 1) 0 ∂P) ≤ Δ + C / Real.sqrt (m : ℝ) := by
  have ht' : t = (m : Time) * s := by exact_mod_cast ht
  let F := batch .output h s m 0 ∘ sampleScores N (fun _ => Upright.M)
  let g := fun a : ℝ => (a - (s : ℝ) * v₀) / ((s : ℝ) * k)
  have hg : Measurable g := by unfold g; fun_prop
  have hc := bar_inputs hm
  have hF := block_law hc .output h s m 0
  have hz := (fromZero_int hc .output h 0 s).aemeasurable
  have hl (i : Fin m) : IdentDistrib (g ∘ samples F i) (scaled N v₀ h k s 0) P P :=
    (sample_law hz hF i).comp hg
  have hd := (sample_indep hz hF).comp (fun _ => g) (fun _ => hg)
  refine join_bound hn hC (scaled_int hm v₀ h k t 0) hi h2 hme hl hd ?_
  filter_upwards [search_event hc.1] with ω hw
  have ha : ∑ i, samples F i ω ≤ scoreFromZero N (fun _ => Upright.M) .output h 0 t ω := by
    rw [ht']
    exact gain_sum hw.1 hw.2 Upright.M s .output h m 0
  rw [Finset.sum_apply, scaled, ht]
  exact normalized_sum hs hk hn v₀ (fun i => samples F i ω) ha

end

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
