/-
Le Chen. The inverse scale b(t) = 1 / X(t) and all PhysicalScaleProps fields. Book, Chapters
15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleInverse
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

namespace PhysicalScale

/-- The inverse scale b(t) of the book, defined at positive times by 1 / X(t)
and at nonpositive times by 0 (never used outside (0, ∞)). -/
def invScale (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then (invArg v t)⁻¹ else 0

lemma invScale_eq_inv_of_pos {v : ℝ → ℝ} {t : ℝ} (ht : 0 < t) : invScale v t = (invArg v t)⁻¹ := by
  simp [invScale, ht]

lemma invScale_one_div {v : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    1 / invScale v t = invArg v t := by
  rw [invScale_eq_inv_of_pos ht]
  simp

lemma invScale_pos {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    {t : ℝ} (ht : 0 < t) : 0 < invScale v t := by
  rw [invScale_eq_inv_of_pos ht]
  exact inv_pos.mpr (invArg_pos hv hcont hpos ht)

lemma invScale_continuousOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    ContinuousOn (invScale v) (Set.Ioi 0) := by
  have hi := (invArg_continuousOn hv hcont hpos).inv₀
    (fun t ht => ne_of_gt (invArg_pos hv hcont hpos (Set.mem_Ioi.mp ht)))
  apply hi.congr
  intro t ht
  simpa using invScale_eq_inv_of_pos (Set.mem_Ioi.mp ht)

lemma invScale_monoOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    MonotoneOn (invScale v) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hs' : 0 < s := Set.mem_Ioi.mp hs
  have ht' : 0 < t := lt_of_lt_of_le hs' hst
  rw [invScale_eq_inv_of_pos hs', invScale_eq_inv_of_pos ht']
  apply (inv_le_inv₀ (invArg_pos hv hcont hpos hs') (invArg_pos hv hcont hpos ht')).mpr
  rcases eq_or_lt_of_le hst with rfl | h
  · exact le_rfl
  · exact (invArg_strictAntiOn hv hcont hpos hs ht h).le

lemma invScale_tendsto_atTop {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    Tendsto (invScale v) atTop atTop := by
  have hXnhds : Tendsto (invArg v) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact lt_trans ha (invArg_pos hv hcont hpos (lt_of_lt_of_le one_pos ht))
    · intro b hb
      have hgb : 0 < b * kappa v b := scaleProd_pos hpos hb
      have hev : ∀ᶠ t : ℝ in atTop, t⁻¹ < b * kappa v b :=
        (tendsto_order.1 tendsto_inv_atTop_zero).2 (b * kappa v b) hgb
      filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with t ht1 ht2
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht2
      have hX0 := invArg_pos hv hcont hpos ht0
      have hXg := (invArg_spec hv hcont hpos ht0).2
      by_contra hle
      have hbx : b ≤ invArg v t := le_of_not_gt hle
      have hm := (scaleProd_strictMonoOn hv hpos).monotoneOn
        (a := b) (b := invArg v t) hb hX0 hbx
      have ht1' : 1 / t < b * kappa v b := by simpa [one_div] using ht1
      rw [← hXg] at ht1'
      linarith
  have hXev : ∀ᶠ t in atTop, invArg v t ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact Set.mem_Ioi.mpr (invArg_pos hv hcont hpos (lt_of_lt_of_le one_pos ht))
  have hX0 : Tendsto (invArg v) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (invArg v) hXnhds hXev
  have hB : Tendsto (fun t : ℝ => (invArg v t)⁻¹) atTop atTop :=
    hX0.inv_tendsto_nhdsGT_zero
  refine Filter.Tendsto.congr' ?_ hB
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (invScale_eq_inv_of_pos (lt_of_lt_of_le one_pos ht)).symm

lemma invScale_inverse {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    (t : ℝ) (ht : 0 < t) : t * kappa v (1 / invScale v t) = invScale v t := by
  have hXt := (invArg_spec hv hcont hpos ht).2
  have hX0 := invArg_pos hv hcont hpos ht
  rw [invScale_one_div ht, invScale_eq_inv_of_pos ht]
  field_simp [ne_of_gt hX0, ne_of_gt ht] at hXt ⊢
  nlinarith [hXt]

lemma invScale_sqrt_ratio {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    invScale v t / invScale v s ≤ Real.sqrt (t / s) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hBs := invScale_pos hv hcont hpos hs
  have hBt := invScale_pos hv hcont hpos ht
  have hinv_s := invScale_inverse hv hcont hpos s hs
  have hinv_t := invScale_inverse hv hcont hpos t ht
  have hXst : invArg v t ≤ invArg v s := by
    rcases eq_or_lt_of_le hst with rfl | h
    · exact le_rfl
    · exact (invArg_strictAntiOn hv hcont hpos hs ht h).le
  have h1inv : 1 / invScale v t ≤ 1 / invScale v s := by
    rw [invScale_one_div ht, invScale_one_div hs]
    exact hXst
  have hr := kappa_ratio_le hv (one_div_pos.mpr hBt) h1inv
  have hκt : kappa v (1 / invScale v t) = invScale v t / t := by
    rw [eq_div_iff (ne_of_gt ht), mul_comm]
    exact hinv_t
  have hκs : kappa v (1 / invScale v s) = invScale v s / s := by
    rw [eq_div_iff (ne_of_gt hs), mul_comm]
    exact hinv_s
  rw [hκt, hκs] at hr
  have hsimp_t : (invScale v t / t) / (1 / invScale v t) =
      (invScale v t) ^ 2 / t := by
    field_simp
  have hsimp_s : (invScale v s / s) / (1 / invScale v s) =
      (invScale v s) ^ 2 / s := by
    field_simp
  rw [hsimp_t, hsimp_s] at hr
  have hcross : (invScale v t) ^ 2 * s ≤ (invScale v s) ^ 2 * t :=
    (div_le_div_iff₀ ht hs).mp hr
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (pow_pos hBs 2) hs]
  linarith

theorem invScale_props {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hcont : Continuous (kappa v)) (hpos : StrictSpeedGain v) :
    PhysicalScaleProps v (invScale v) :=
  ⟨fun _t ht => invScale_pos hv hcont hpos ht,
    invScale_continuousOn hv hcont hpos,
    invScale_monoOn hv hcont hpos,
    invScale_tendsto_atTop hv hcont hpos,
    fun t ht => invScale_inverse hv hcont hpos t ht,
    fun _s _t hs hst => invScale_sqrt_ratio hv hcont hpos hs hst⟩

end PhysicalScale

end TetrominoDeposition.Cell
