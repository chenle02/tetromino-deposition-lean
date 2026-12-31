/-
Le Chen. The loss: every path from a bounded interval is expensive with a probability
bounded below. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ForceLoss
public import TetrominoDeposition.Shells.ForceRange
public import TetrominoDeposition.Shells.ForceEvent
public import TetrominoDeposition.Shells.Interior.ExitOne
public import TetrominoDeposition.Shells.Interior.InteriorLine
public import TetrominoDeposition.Shells.Diameter.Association
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.ForceProof

open Cell (AxisZ)
open Diameter (panel slab Region ClockLaw)
open Graphical (Counts)
open Variables (Scales)
open ForceEvent

universe u

/-- The number of intervals. A power below one loses to the number itself. -/
lemma pieces_enough {b δ L : ℝ} (hb : b < 1) (hδ : 0 < δ) :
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
    _ = δ * m := by
        rw [mul_assoc,← Real.rpow_add hm0,sub_add_cancel,Real.rpow_one]

/-- P:tt-force, part 2. -/
theorem force {α : unitInterval} (hα : 0 < (α:ℝ)) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks α P N M) {S : Scales}
    (hS : S.Physical (Cell.velocity P N (Cell.marks ∘ M)))
    (hc : Interior.Costs (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S
      (Cell.velocity P N (Cell.marks ∘ M)))
    (cond : Cell.ConditionalShortfall.{u}) (hin : Cell.ShortfallInputs.{u} α S.B) :
    Interior.Force (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S
      (Cell.velocity P N (Cell.marks ∘ M) 0) := by
  intro K H hK hH
  set f := Prod.map (Cell.stored N M) (Cell.stored N M) with hfdef
  set v := Cell.velocity P N (Cell.marks ∘ M) with hvdef
  have cut : ∀ X, RegularAxis X → Cutting X := fun X hX => (cuttingPlanarity X hX).1
  have mf : Measurable f := (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)
  have hμ : IsProbabilityMeasure ((P.prod P).map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have law : ClockLaw ((P.prod P).map f) := clockLawSupply axisShift α Ω P N M hm
  have reg : ∀ᵐ w ∂P.prod P, RegularAxis (f w) := by
    filter_upwards [AxisShift.quiet_pair hm 0] with w hw using hw.1
  obtain ⟨δ,t₁,c,hδ,ht₁,hcD,hloss⟩ := ForceLoss.history_loss hα axisShift cond hin
  have ht0 := hS.t₀_pos
  have hB0 := hS.pos _ ht0
  let L := H + 2/S.B S.t₀
  have hL : 0 < L := by positivity
  obtain ⟨m,hm1,hmL⟩ := pieces_enough (b := S.b) (L := L*S.R) (by linarith [hS.b_lt]) hδ
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := Interior.exit_tail hC (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨D,hKD,hD,hrange⟩ := ForceRange.range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k K H hK.le
  let ρ := S.R * (m:ℝ)^S.b
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hS.R_ge
    (Real.one_le_rpow hm1' (hS.a_pos.trans hS.ab).le)
  let D' := D*ρ^2
  have hD' : 1 ≤ D' := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hρ)
  have hp := hcD D' hD'
  refine ⟨1/2 * (c D')^m,by positivity,?_⟩
  filter_upwards [hrange,eventually_ge_atTop (m*max S.t₀ t₁)] with t hr ht
  intro a y
  let s := t/m
  have hms : (m:ℝ)*s = t := mul_div_cancel₀ t hm0.ne'
  have hs : max S.t₀ t₁ ≤ s := (le_div_iff₀' hm0).mpr ht
  have hs0 : S.t₀ ≤ s := (le_max_left _ _).trans hs
  have hsp : 0 < s := ht0.trans_le hs0
  have hst : s ≤ t := by rw [← hms]; exact le_mul_of_one_le_left hsp.le hm1'
  have htp : 0 < t := hsp.trans_le hst
  have hBs := hS.pos s hsp
  have hBt := hS.pos t htp
  have hratio : S.B t ≤ ρ * S.B s := by
    have h1 := (hS.ratios s t hs0 hst).2.1
    rw [show t/s = m by rw [← hms]; field_simp] at h1
    exact (div_le_iff₀ hBs).mp h1
  let J := siteWindow y (D*S.W t)
  let I := siteWindow y (K*S.W t)
  let R : Region := ⟨a,a+t,J⟩
  obtain ⟨G,hG⟩ := leaves_read a t (v 0) (H*S.B t) I J
  choose E hE using fun j : ℕ => cheap_read (a+j*s) s (v 0) (δ*S.B s) J
  have real_map {A : Set AxisZ} (hA : MeasurableSet A) :
      ((P.prod P).map f).real A = (P.prod P).real (f ⁻¹' A) := by
    rw [measureReal_def,measureReal_def,Measure.map_apply mf hA]
  have hGp : 1/2 ≤ ((P.prod P).map f).real Gᶜ := by
    have h1 : ((P.prod P).map f).real G ≤ 1/2 := by
      rw [real_map hG.1]
      refine le_trans ?_ ((hprob t (hs0.trans hst) a y u hu).trans hu')
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with w hw hx hcc
      obtain ⟨p,hp',hi,hl,hout⟩ := (hG.2 _ hw).mp hx
      refine hout (hr a y _ (cut _ hw) hcc p hp'.1 ?_ ?_ hi hl)
      · rw [hp'.2.1]; exact le_rfl
      · rw [hp'.2.2]; exact le_rfl
    rw [probReal_compl_eq_one_sub hG.1]; linarith
  have hEp (j : ℕ) : c D' ≤ ((P.prod P).map f).real (E j)ᶜ := by
    rw [real_map (hE j).1.compl]
    refine (hloss Ω P N M hm D' hD' s ((le_max_right _ _).trans hs) (a+j*s) y).trans ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [reg] with w hw hx hmem
    obtain ⟨p,⟨hp',hin'⟩,hl⟩ := ((hE j).2 _ hw).mp hmem
    refine absurd hl (not_lt.mpr (hx p hp' ?_))
    have h1 := hin' p.first ⟨hp'.1.1,le_rfl,hp'.1.2.2.1⟩
    rw [← Diameter.splice_start (cut _ hw) hp'.1] at h1
    refine (show |(p.start:ℝ)-y| ≤ D*S.W t from h1).trans ?_
    change D*S.B t^2 ≤ D*ρ^2*S.B s^2
    rw [mul_assoc,← mul_pow]
    gcongr
  obtain ⟨U,mU,hGU,hEU,-,hU⟩ := together law (D := R) (show a < a+t by linarith)
    (Diameter.site_finite _ _) hG.1 (leaves_increasing cut hG R) hp.le m fun j hj => by
      have h1 : (j:ℝ)*s + s ≤ t := by
        have h2 : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
        calc (j:ℝ)*s+s = (j+1)*s := by ring
          _ ≤ m*s := by gcongr
          _ = t := hms
      have h2 : 0 ≤ (j:ℝ)*s := by positivity
      exact ⟨(hE j).1,cheap_local (show a ≤ a+j*s by linarith)
        (show a+j*s+s ≤ a+t by linarith) subset_rfl (hE j),
        cheap_increasing cut (hE j) R,hEp j⟩
  have hlow : 1/2 * (c D')^m ≤ ((P.prod P).map f).real Uᶜ :=
    (mul_le_mul_of_nonneg_right hGp (by positivity)).trans hU
  rw [probReal_compl_eq_one_sub mU,real_map mU] at hlow
  refine le_trans ?_ (show (P.prod P).real (f ⁻¹' U) ≤ 1 - 1/2 * (c D')^m by linarith)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [reg] with w hw hx
  obtain ⟨q,hq,hi,hl⟩ := hx
  by_contra hout
  have hout' : f w ∉ U := hout
  have hin' : q.Confined none J := by
    by_contra hh
    exact hout' (hGU ((hG.2 _ hw).mpr ⟨q,hq,hi,hl,hh⟩))
  have htot := total (cut _ hw) hsp.le m (l := δ*S.B s) (v := v 0) (J := J)
    (by rw [hms]; exact hq) hin' fun j hj hch => hout' (hEU j hj (((hE j).2 _ hw).mpr hch))
  have hb : S.B S.t₀ ≤ S.B t := hS.mono (mem_Ioi.mpr ht0) (mem_Ioi.mpr htp) (hs0.trans hst)
  have h2 : 2 ≤ 2/S.B S.t₀ * S.B t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hB0]; linarith
  have h3 : L * S.B t < m*(δ*S.B s) := by
    calc L * S.B t ≤ L * (ρ * S.B s) := by gcongr
      _ = L*S.R*(m:ℝ)^S.b * S.B s := by simp only [ρ]; ring
      _ < δ*m*S.B s := mul_lt_mul_of_pos_right hmL hBs
      _ = _ := by ring
  have h4 : L * S.B t = H*S.B t + 2/S.B S.t₀*S.B t := by simp only [L]; ring
  linarith

end TetrominoDeposition.Shells.ForceProof
