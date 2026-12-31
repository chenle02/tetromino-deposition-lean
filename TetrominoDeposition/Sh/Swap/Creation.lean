/- Le Chen. J1–J3. J2. Choose the strip tolerance before the matching constants, then fix the spacing. -/
module

public import TetrominoDeposition.Sh.Swap.CreateAt
public import TetrominoDeposition.Ordered.Radii
public import TetrominoDeposition.Ordered.Tuning

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Setting

variable {M : Space} {B : Setting}

lemma cover_levels (hg : B.Geometry) (hr : B.ρ < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ levels n B.ρ, 1 ≤ j ∧ ∃ e, B.h * radius j = radius e := by
  obtain ⟨e,he⟩ := hg.2.2.2.1
  have ht : Tendsto (fun n : ℕ => (1-B.ρ/2) * Real.log n / Real.log 2) atTop atTop :=
    (Tendsto.const_mul_atTop (by linarith : 0 < 1-B.ρ/2)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
        (Real.log_pos (by norm_num))
  filter_upwards [ht.eventually_ge_atTop (e+1:ℕ)] with n hn j hj
  have h : e+1 ≤ j := by
    have h' := (hn.trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1)
    exact_mod_cast h'
  refine ⟨by omega,j-e,?_⟩
  rw [he]
  unfold radius
  conv_lhs => rw [show j = j-e+e by omega,pow_add]
  field_simp

lemma spacing (hg : B.Geometry) (hM : M.Law) (hU : B.ShellInput M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℕ, 0 < b ∧ 2 / (2:ℝ)^b ≤ B.h ∧
      ∀ t : Trial, t.B = B → ∀ j ∈ t.indices, (M.fresh.map values).real (t.strips b j)ᶜ ≤ δ := by
  have hm := hM.1
  have hν : IsProbabilityMeasure M.fresh := by unfold Space.fresh; infer_instance
  have hv : IsProbabilityMeasure (M.fresh.map values) :=
    (Measure.isProbabilityMeasure_map_iff Radii.values_meas'.aemeasurable).mpr hν
  obtain ⟨e,he⟩ := hg.2.2.2.1
  obtain ⟨b,hb,hbe⟩ := ((Radii.strips_rare hU.2.2.1 hδ).and
    (eventually_ge_atTop (e+1))).exists
  refine ⟨b,by omega,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbe) hg.2.2.1.1.le
    refine le_trans (le_of_eq ?_) hh
    rw [he,pow_succ]; field_simp
  intro t ht j _
  unfold Trial.strips
  rw [ht]
  exact hb _ hg.1 _ hg.2.2.2.2.2 j _ fun _ hi => hi.2

theorem creation {g : ℝ → ℝ} (hp : B.S.Physical g) (hM : M.Law)
    (hg : B.Geometry) (hU : B.ShellInput M) (hb₀ : 0 < B.b₀)
    (hr : B.ρ ∈ Ioo 0 (1/2)) (hζ : B.ζ ∈ Ioc 0 B.ρ)
    (h : B.MatchingInput M) : B.Creation M := by
  have hlo := Ordered.slope_pos hr.1
  obtain ⟨ε,hε,hε',hsmall⟩ := Ordered.tolerance (half_pos hlo)
  have hη : ε^200/2 ∈ Ioo (0:ℝ) 1 := by
    have he : ε ^ (200:ℕ) ≤ 1 := pow_le_one₀ hε.le hε'.le
    exact ⟨by positivity,by linarith⟩
  obtain ⟨p,C,K,d,hp',hC,hK,hd,hmatch⟩ := h _ hη
  have hq := hp'.1
  obtain ⟨b,hb,hb',hguard⟩ := spacing hg hM hU
    (by positivity : 0 < ε^200/2 / (1+C/(p/2)))
  obtain ⟨L,hL,hshell⟩ := hU.2.2.2.2
  refine ⟨ε^200/2,p,C,K+12996*(L+2),min d 4,b,hη,hp',hC,by positivity,
    by positivity,hb,hb',?_⟩
  have hvol := Family.bulk_pos (F := Trial.cutFamily B.ζ) (by exact zero_lt_one) hζ.1 hr.1
  have hcount := tendsto_natCast_atTop_atTop.eventually (Ordered.large_count hr.1 hr.2 b)
  filter_upwards [eventually_ge_atTop 1,hmatch,hshell,hvol,hcount,Trial.cap_range hb₀,
    cover_levels hg hr.2] with n hn hm hs hv hcnt hcap hcov
  obtain ⟨R,m,κ,hκ,c,extra,hc,he,H⟩ := hm
  refine ⟨R,m,κ,hκ,c,extra,hc,he,?_⟩
  intro l t ha
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsum : K * (n:ℝ)^(-d) + 12996*(L+2) * (n:ℝ)^(-4:ℝ) ≤
      (K+12996*(L+2)) * (n:ℝ)^(-min d 4) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn'
        (neg_le_neg (min_le_left _ _))) hK.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn'
        (neg_le_neg (min_le_right _ _))) (by positivity))
  have hz : t.scale ≠ 0 := by rw [Trial.scale_eq]; exact hv
  obtain ⟨τ,hτ,hv',hv''⟩ := Trial.normalize (t := t) hn (hζ.2.trans_lt hr.2) hz
  have hfail := Trial.losses_bound (t := t) (τ := τ) (K := L) hM hg hU hc hcov hq hC
    ⟨hε,hε'⟩ (extra := extra) he (hguard t rfl) hs hn' (hsmall n hn' _ hcnt.2.1) hL
  exact ⟨fun o _ _ hj => Trial.density (t := t) hM hc o hj,
    Trial.enlarged (t := t) (H l ha) ((le_add_of_nonneg_right (by positivity)).trans hsum),
    Trial.create_at (t := t) hp hM hg hU hcap.1 hcap.2 hc hb' hcov hq ha (H l ha)
      (by positivity) hn hz hv' hv'' (by positivity) hfail hsum⟩

end Setting

end TetrominoDeposition.Sh.Swap
