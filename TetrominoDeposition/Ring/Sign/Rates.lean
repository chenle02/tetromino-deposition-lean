/-
Le Chen. Speeds per launch and the comparison of two rings. For T:ring-sign, Steps 1 and 5:
Book, Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Kept
public import TetrominoDeposition.Ring.CountLimit
public import TetrominoDeposition.Ring.StationaryStep
public import Mathlib.Analysis.Subadditive

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {L : ℕ} [NeZero L]

/-- The largest score. -/
def crest (η : ZMod L → ℤ) : ℝ := peak fun z => (η z : ℝ)

lemma crest_int (η : ZMod L → ℤ) : ∃ x, crest η = η x := peak_attained _

lemma le_crest (η : ZMod L → ℤ) (x : ZMod L) : (η x : ℝ) ≤ crest η :=
  le_peak (fun z => (η z : ℝ)) x

/-- The larger ring is ahead at its best site. -/
lemma cut_crest {k b : ℤ} {η : ZMod L → ℤ} {ξ : ZMod (L+1) → ℤ} (h : Cut k η ξ b) :
    crest η + b ≤ crest ξ := by
  obtain ⟨x, hx⟩ := crest_int η
  have hl := lift_mem (k+1) x
  have := h (lift (k+1) x) (by omega) (by omega)
  rw [lift_cast] at this
  rw [hx]
  refine le_trans ?_ (le_crest ξ (lift (k+1) x : ℤ))
  exact_mod_cast this

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma letters_iid (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IID (streamLaw L μ) (letterLaw L μ) (fun z : Stream L => z) := stream_iid L μ

/-- The mean of the best sum of a height and a score, after n launches from zero. -/
def bestMean (μ : Measure Mark) [IsProbabilityMeasure μ] (η : ZMod L → ℤ) (n : ℕ) : ℝ :=
  ∫ z, meet (height z n) η ∂streamLaw L μ

/-- The scores and the heights have one mean. -/
lemma best_scores (ha : Admissible L μ) (η : ZMod L → ℤ) (n : ℕ) :
    bestMean μ η n = ∫ z, crest (pullWord η (past z n)) ∂streamLaw L μ := by
  have h := letters_iid L μ
  rw [bestMean, ← past_reverse (W := fun z : Stream L => z) h
    (fun l => crest (pullWord η l)) n]
  refine integral_congr_ae ?_
  filter_upwards [h.fits_ae ha] with z hz
  have := meet_run (hz n) 0 η
  simp only [height, past, this]
  simp [meet, crest]

lemma best_int (η : ZMod L → ℤ) (n : ℕ) :
    Integrable (fun z => meet (height z n) η) (streamLaw L μ) :=
  prefix_integrable (letters_iid L μ) n (fun p => meet p η)

lemma flat_subadditive (ha : Admissible L μ) :
    Subadditive (fun n => bestMean (L := L) μ 0 n) := by
  intro m n
  have h := letters_iid L μ
  have e : ∫ z, peak (height (later m z) n) ∂streamLaw L μ = bestMean (L := L) μ 0 n := by
    have hp := later_preserving L μ m
    have := (hp.hasLaw).integral_comp (f := fun z => peak (height z n))
      (prefix_integrable h n peak).aestronglyMeasurable
    simpa only [bestMean, meet_zero_right, comp_def] using this
  have i₂ : Integrable (fun z => peak (height (later m z) n)) (streamLaw L μ) :=
    (later_preserving L μ m).integrable_comp_of_integrable (prefix_integrable h n peak)
  have i₁ := prefix_integrable h m peak
  change bestMean μ 0 (m+n) ≤ bestMean μ 0 m + bestMean μ 0 n
  rw [← e]
  simp only [bestMean, meet_zero_right]
  rw [← integral_add i₁ i₂]
  refine integral_mono_ae (prefix_integrable h (m+n) peak) (i₁.add i₂) ?_
  filter_upwards [(h.later m).fits_ae ha] with z hz
  have e' : height z (m+n) = run ((List.range n).map (later m z)) (height z m) := by
    simp only [height, List.range_add, List.map_append, List.map_map, run, List.foldl_append]
    rfl
  simp only [e']
  exact peak_upper (hz n) _

/-- The mean of the maximum is at least the speed per launch times the count. -/
theorem flat_linear (ha : Admissible L μ) (n : ℕ) :
    launchSpeed L μ * n ≤ bestMean (L := L) μ 0 n := by
  have h := letters_iid L μ
  have hs := flat_subadditive ha
  have ht : Tendsto (fun n : ℕ => bestMean (L := L) μ 0 n / n) atTop (𝓝 (launchSpeed L μ)) := by
    have := peak_limit ha h
    simp only [integral_div] at this
    simpa only [bestMean, meet_zero_right] using this
  have hb : BddBelow (range fun n : ℕ => bestMean (L := L) μ 0 n / n) := ht.bddBelow_range
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [bestMean, meet_zero_right, height, run, peak]
  · have := hs.lim_le_div hb hn.ne'
    rw [tendsto_nhds_unique (hs.tendsto_lim hb) ht] at this
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp this

/-- **One comparison.** A linear lower bound passes from L to L+1 sites, with the gain
of the prescribed blocks when a mark interacts. -/
theorem best_step (hc : CutChoice) (ha : Admissible L μ) (ha' : Admissible (L+1) μ)
    {η : ZMod L → ℤ} {ξ : ZMod (L+1) → ℤ} {k : ℤ} (hk : Cut k η ξ 0) {s : ℝ}
    (hs : ∀ n : ℕ, s * n ≤ bestMean μ η n) (n : ℕ) :
    s * ((L:ℝ) * ((L:ℝ)+1)⁻¹) * n ≤ bestMean μ ξ n ∧
    ∀ g, Cell.interacting g → s * ((L:ℝ) * ((L:ℝ)+1)⁻¹) * n +
      ((n / (10*L+1) : ℕ) : ℝ) * (μ.real {g} / ((L:ℝ)+1)) ^ (10*L+1) ≤ bestMean μ ξ n := by
  let s₀ : State L := (η, ξ, k)
  have hl := kept_linear (letters_iid L μ) (W := fun w : ℕ → Tick L => w) (ticks_iid μ) s n
    (fun l => crest (pullWord η l)) 0 (fun k => by
      rw [zero_add]
      have := hs k
      rw [best_scores ha] at this
      exact this)
  rw [zero_add] at hl
  have ez : bestMean μ ξ n =
      ∫ w, crest (pullWord ξ (past (anchors s₀ w) n)) ∂ticks L μ := by
    rw [best_scores ha', past_mean (letters_iid (L+1) μ)
      (fun l => crest (pullWord ξ l)), past_mean (anchors_iid μ s₀) (fun l => crest (pullWord ξ l))]
  have i₁ : Integrable (fun w => crest (pullWord η (keptPrefix w n))) (ticks L μ) := by
    have := past_int (W := fun w : ℕ → Tick L => w) (ticks_iid (L := L) μ)
      (fun l => crest (pullWord η (kept l))) n
    simpa only [kept_past] using this
  have i₂ : Integrable (fun w => crest (pullWord ξ (past (anchors s₀ w) n))) (ticks L μ) :=
    past_int (anchors_iid μ s₀) (fun l => crest (pullWord ξ l)) n
  have small (w : ℕ → Tick L) : (after s₀ (past w n)).1 = pullWord η (keptPrefix w n) :=
    after_small s₀ w n
  have large (w : ℕ → Tick L) : (after s₀ (past w n)).2.1 =
      pullWord ξ (past (anchors s₀ w) n) := after_large s₀ w n
  rw [ez]
  constructor
  · refine hl.trans (integral_mono_ae i₁ i₂ ?_)
    filter_upwards [ticks_fit ha] with w hw
    have h := keep_holds hc hw (s₀ := s₀) (J := 0) (b := 0) hk n
    rw [zero_add] at h
    have := cut_crest h
    rw [small, large, Int.cast_zero, add_zero] at this
    exact this
  · intro g hg
    have i₃ : Integrable (fun w => (gain s₀ g w n : ℝ)) (ticks L μ) := by
      refine Integrable.of_bound (C := n)
        ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (gain_meas s₀ g).eval).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_natCast, Nat.cast_le]
      classical
      calc gain s₀ g w n ≤ ∑ _t ∈ Finset.range (n / (10*L+1)), 1 :=
            Finset.sum_le_sum fun t _ => by split_ifs <;> omega
        _ ≤ n := by simpa using Nat.div_le_self _ _
    rw [← gain_mean μ s₀ g n]
    refine (add_le_add_left hl _).trans ?_
    rw [← integral_add i₁ i₃]
    refine integral_mono_ae (i₁.add i₃) i₂ ?_
    filter_upwards [ticks_fit ha] with w hw
    have := cut_crest (gain_holds hc hg hw (s₀ := s₀) hk n)
    rw [small, large, Int.cast_natCast] at this
    exact this

/-- The speed of the ring of L sites in physical time. -/
def siteSpeed (L : ℕ) (μ : Measure Mark) : ℝ :=
  if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; L * launchSpeed L μ

lemma siteSpeed_eq (L : ℕ) [NeZero L] (μ : Measure Mark) :
    siteSpeed L μ = L * launchSpeed L μ := by
  simp [siteSpeed, NeZero.ne L]

/-- **The strict step.** -/
theorem speed_step (hc : CutChoice) (ha : Admissible L μ) (ha' : Admissible (L+1) μ) {g : Mark}
    (hg : Cell.interacting g) (hm : μ {g} ≠ 0) : siteSpeed L μ < siteSpeed (L+1) μ := by
  have hL : (0:ℝ) < (L:ℝ)+1 := by positivity
  let m := 10*L+1
  let q := (μ.real {g} / ((L:ℝ)+1)) ^ m
  have hq : 0 < q := by
    have : 0 < μ.real {g} := ENNReal.toReal_pos hm (measure_ne_top _ _)
    positivity
  have hk : Cut (L := L) 0 0 0 0 := fun _ _ _ => by simp
  have hb (n : ℕ) := (best_step hc ha ha' hk (fun n => flat_linear ha n) n).2 g hg
  have ht : Tendsto (fun n : ℕ => bestMean (L := L+1) μ 0 n / n) atTop
      (𝓝 (launchSpeed (L+1) μ)) := by
    have := peak_limit ha' (letters_iid (L+1) μ)
    simp only [integral_div] at this
    simpa only [bestMean, meet_zero_right] using this
  have hm' : Tendsto (fun j : ℕ => m * (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans
      (Nat.le_mul_of_pos_left _ (by unfold m; omega))) tendsto_id
  have hlim := ge_of_tendsto (ht.comp hm') (b := launchSpeed L μ * ((L:ℝ) * ((L:ℝ)+1)⁻¹) + q / m)
    (Eventually.of_forall fun j => by
      have hp : (0:ℝ) < ((m * (j+1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by unfold m; omega) (Nat.succ_pos j)
      have := hb (m * (j+1))
      rw [show m * (j+1) / (10*L+1) = j+1 from Nat.mul_div_cancel_left _ (by omega)] at this
      rw [comp_apply, le_div_iff₀ hp]
      refine le_trans (le_of_eq ?_) this
      have hm₀ : (m:ℝ) ≠ 0 := by unfold m; positivity
      change (launchSpeed L μ * ((L:ℝ) * ((L:ℝ)+1)⁻¹) + q / m) * ((m * (j+1) : ℕ) : ℝ) =
        launchSpeed L μ * ((L:ℝ) * ((L:ℝ)+1)⁻¹) * ((m * (j+1) : ℕ) : ℝ) + ((j+1 : ℕ) : ℝ) * q
      push_cast
      field_simp)
  rw [siteSpeed_eq, siteSpeed_eq]
  have hq' : 0 < q / m := div_pos hq (by unfold m; positivity)
  have : launchSpeed L μ * ((L:ℝ) * ((L:ℝ)+1)⁻¹) < launchSpeed (L+1) μ := by linarith
  have := mul_lt_mul_of_pos_left this hL
  push_cast
  calc (L:ℝ) * launchSpeed L μ = ((L:ℝ)+1) * (launchSpeed L μ * ((L:ℝ) * ((L:ℝ)+1)⁻¹)) := by
        field_simp
    _ < _ := this

end TetrominoDeposition.Ring.Sign
