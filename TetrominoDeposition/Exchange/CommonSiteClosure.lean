/-
Le Chen. P:tt-time, E:tt-late-mass: the meeting of the winners and the late cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CommonTransfer
public import TetrominoDeposition.Exchange.CommonSiteTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Shells.Variables (Scales)
open Graphical (Counts Time)
open Cell.Chord (Film frames flags)

lemma cuts_range (α N : ℝ) : ∀ᵐ o ∂cuts α N, o.1 ∈ Ioo 0 N := by
  have h : ∀ᵐ t ∂(ENNReal.ofReal α • volume.restrict (Ioo 0 N)), t ∈ Ioo 0 N :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma weight_nonneg {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts) (B : Ω → Cell.Bits)
    (α : ℝ) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω) (n : ℕ) (l : Ordered.Offers) (o : Cut)
    (ω : Ω) : 0 ≤ ((priceFamily N B α W ζ g good).sample n l).weight o ω := by
  classical
  refine add_nonneg ?_ ?_
  · change 0 ≤ ite _ _ _
    split_ifs
    · exact integral_nonneg fun bp => add_nonneg (le_max_right _ _) (le_max_right _ _)
    · exact le_rfl
  · change 0 ≤ ite _ _ _
    split_ifs
    · unfold PriceSample.meetCount
      split_ifs <;> norm_num
    · exact le_rfl

/-- An allowed list lies in the window of its largest gap. -/
lemma allowed_window {l : Ordered.Offers} {n W g R : ℝ} (h : l.allowed n W g)
    (hR : 4*n^g*W ≤ R) : (∀ k, l.site k ∈ siteWindow 0 R) ∧ l.j ∈ siteWindow 0 R := by
  obtain ⟨h0,h1⟩ := h
  have hlt (k) : (l.site k:ℝ) < l.j := Int.cast_lt.mpr (h1 k).1
  have hj : (0:ℝ) ≤ l.j ∧ (l.j:ℝ) ≤ 4*n^g*W := by
    rcases h0 with h | ⟨k,hk⟩
    · have := (h1 ⟨0,l.nonempty⟩)
      have h2 := hlt ⟨0,l.nonempty⟩
      rw [h] at this h2 ⊢
      simp only [Int.cast_zero] at this h2 ⊢
      exact ⟨le_rfl,by linarith [this.2.2]⟩
    · have := h1 k
      have h2 := hlt k
      rw [hk] at this h2
      simp only [Int.cast_zero,sub_zero] at this h2
      exact ⟨h2.le,this.2.2⟩
  refine ⟨fun k => ?_,?_⟩
  · change |(l.site k:ℝ)-0| ≤ R
    rw [sub_zero,abs_le]
    have := (h1 k).2.2
    have := hlt k
    constructor <;> linarith
  · change |(l.j:ℝ)-0| ≤ R
    rw [sub_zero,abs_of_nonneg hj.1]
    exact hj.2.trans hR

/-- X05 part two. -/
theorem commonSiteSupply.{u} : CommonSiteSupply.{u} := by
  intro α hα Ω _ P _ N B hN h v S hS hC b ζ g η good hb hζ hζ' hη hηa hηb hg hg4 hgζ hG F hpaths
  obtain ⟨ρ,hρp,hρ,-⟩ := Cell.Chord.build_model hN
  have hκ : ζ/(2+2*ζ) ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith⟩
  obtain ⟨ε,c,C,hε,hc,hC0,hT⟩ := hC ρ hρ _ hκ
  obtain ⟨K,hK,hK'⟩ := hpaths 1 one_pos
  have hgr : g < S.a*ζ := by nlinarith [hS.a_pos]
  have htop : Tendsto (fun n : ℕ => (n:ℝ)^(1+ζ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine ⟨min c 1,C+K,lt_min hc one_pos,by positivity,?_⟩
  filter_upwards [htop.eventually hT,hK',scale_room hS hζ hgr,slack_room b hζ hε,
    eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 l hl
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h5
  have hn0 : (0:ℝ) < n := by linarith
  have hT0 : (0:ℝ) < (n:ℝ)^(1+ζ) := by positivity
  set hor : Time := ((n:ℝ)^(1+ζ)).toNNReal with hhor
  have hor' : (hor:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ hT0.le
  have hscale : ((n:ℝ)^(1+ζ))^(1-ζ/(2+2*ζ)) = (n:ℝ)^(1+ζ/2) := by
    rw [← Real.rpow_mul hn0.le]
    congr 1
    field_simp
    ring
  rw [hscale] at h1
  set W := S.W ((n:ℝ)^(1+ζ/2)) with hW
  set β := ((n:ℝ)^(1+ζ))^ε with hβ
  obtain ⟨hwin,hwj⟩ := allowed_window hl h3
  -- the exceptional event of the common site
  have p1 : P {ω | ¬ GoodSlab (N ω) (B ω) hor W β} ≤
      ENNReal.ofReal (C*(n:ℝ)^(-(min c 1))) := by
    refine (clock_slab hN hρ hor W β).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ.prod ρ) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hor']
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [← Real.rpow_mul hn0.le]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    have := min_le_left c 1
    nlinarith
  have p2 := (h2 l hl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right c 1))) hK.le))
  have hsum : ENNReal.ofReal ((C+K)*(n:ℝ)^(-(min c 1))) =
      ENNReal.ofReal (C*(n:ℝ)^(-(min c 1))) + ENNReal.ofReal (K*(n:ℝ)^(-(min c 1))) := by
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hsum]
  refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add p1 p2))
  refine measure_mono_ae ?_
  filter_upwards [hG.2.1] with ω hω hbad
  by_contra hno
  rw [mem_union,not_or] at hno
  obtain ⟨hs,hp⟩ := hno
  have hs' : GoodSlab (N ω) (B ω) hor W β := not_not.mp hs
  have hp' := not_not.mp hp
  obtain ⟨Y,hY,hTog⟩ := hs'
  have hgood := hG.2.2.1 ω hω
  have hh : (0:ℝ) < hor := by rw [hor']; exact hT0
  rcases hbad with hbad | hbad
  · refine hbad ⟨hω,?_⟩
    have := winners_meet hgood hY hh hTog hwin hwj
    rwa [hor'] at this
  · refine hbad ?_
    filter_upwards [hp',cuts_range F.α (F.N n)] with o ho hr hlate
    by_contra hne
    have hpos := lt_of_le_of_ne (weight_nonneg N B α (fun n => S.W n) ζ g good n l o ω)
      (Ne.symm hne)
    have hP := ho hpos
    have hFN : F.N n = hor := hor'.symm
    rw [hFN] at hP hlate hr
    exact no_late_cut hgood hY hh hTog h4 hwin hwj hlate hr.2.le hP

end TetrominoDeposition.Exchange
