/-
Le Chen. Square V.3 Chapter 20. The number of panels is fixed before the duration and the
probability space. Only confined crossings are needed. Compare Shells.ForceProof.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Partition
public import TetrominoDeposition.Sh.PanelBands.Obstruction

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelBands
open Graphical Shells
open Variables (Scales)
open Cell (AxisZ)
universe u

private lemma many_panels {b δ L : ℝ} (hb : b < 1) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ L * (m:ℝ)^b < δ * m := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (L/δ))
  obtain ⟨m,h1,hm⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨m,hm,?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : L < δ * (m:ℝ)^(1-b) := by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp h1
  calc L * (m:ℝ)^b < δ * (m:ℝ)^(1-b) * (m:ℝ)^b :=
        mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hm0 b)
    _ = δ * m := by rw [mul_assoc,← Real.rpow_add hm0,sub_add_cancel,Real.rpow_one]

variable {S : Scales} {g : ℝ → ℝ} {v k d r t₀ : ℝ}

lemma force (hs : S.Physical g) (hd : 0 < d) (hr : 0 < r) (hk : 0 < k)
    (htail : Tail.{u} S v k d r t₀) {D H : ℝ} (hD : 0 < D) (hH : 0 < H) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, a+t ≤ 0 → ∀ y : ℤ,
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (D*S.W t) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
      ∀ B : Set AxisZ, Reads (fun X => ∃ q, BoxCrossing v a (a+t) (H*S.B t) J X q) B →
        (law P N).real B ≤ 1-p := by
  let c := k/(4*r)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨m,hm,hm'⟩ := many_panels (L := (H+2)*S.R)
    (lt_trans hs.b_lt (by norm_num : (1:ℝ)/2 < 1)) hc
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm₁
  obtain ⟨l,hl⟩ := bins_cover hs hd (D*m)
  have hpos : 0 < 1-Real.exp (-(k/2)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨(1-Real.exp (-(k/2)))^(m*l), pow_pos hpos _,?_⟩
  have hlim : Tendsto (fun t : ℝ => t/m) atTop atTop := tendsto_id.atTop_div_const hm₀
  filter_upwards [hlim.eventually hl,hlim.eventually_ge_atTop S.t₀,
    hlim.eventually_ge_atTop t₀,hlim.eventually (hs.grow.eventually_ge_atTop (2/c)),
    hs.grow.eventually_ge_atTop 1] with t hbins ht hs' hb hb' a ha y J hf hj Ω _ P _ N hn B hB
  let s := t/(m:ℝ)
  have hsp : 0 < s := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  have he : (m:ℝ)*s = t := mul_div_cancel₀ _ hm₀.ne'
  have hst : s ≤ t := (le_mul_of_one_le_left hsp.le hm₁).trans_eq he
  have hrat : t/s = m := (div_eq_iff hsp.ne').mpr he.symm
  have hw := Diameter.power_width_linear hs ht hst
  rw [hrat] at hw
  obtain ⟨f,hf'⟩ := hbins y
  have hcov : ∀ x ∈ J, ∃ j, x ∈ siteWindow (f j) (d*S.W s) := by
    intro x hx
    apply hf' x
    change |(x:ℝ)-y| ≤ D*m*S.W s
    rw [mul_assoc]
    exact (hj hx : |(x:ℝ)-y| ≤ D*S.W t).trans (mul_le_mul_of_nonneg_left hw hD.le)
  have hL : c*S.B s+2 ≤ k/(2*r)*S.B s := by
    have hb₁ := (div_le_iff₀' hc).mp hb
    rw [show k/(2*r) = 2*c by unfold c; field_simp; ring]
    linarith only [hb₁]
  obtain ⟨U,mU,hout,hU⟩ := obstruct hn htail hk hr hm hsp hs' (by rw [he]; exact ha)
    hL hf f hcov
  have hbs := hs.pos s hsp
  have hupper := (hs.ratios s t ht hst).2.1
  rw [hrat,div_le_iff₀ hbs] at hupper
  have hsmall : H*S.B t < m*(c*S.B s)-2 := by
    have step := mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ H+2)
    linarith only [step,mul_lt_mul_of_pos_right hm' hbs,hb']
  have G := gridData hn
  have := G.probability
  refine le_trans ?_ hU
  rw [measureReal_def,measureReal_def,← G.pres.measure_preimage hB.1.nullMeasurableSet,
    ← G.pres.measure_preimage mU.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.reg] with ω hx hω
  obtain ⟨q,⟨hq,hq'⟩,hqJ⟩ := (hB.2 _ hx).mp hω
  by_contra hu
  have hsum := total hsp.le (m := m) (a := a) (by rw [he]; exact hq) hqJ (hout _ hx hu)
  exact hsmall.not_ge (hsum.trans hq')

end TetrominoDeposition.Sh.PanelBands
