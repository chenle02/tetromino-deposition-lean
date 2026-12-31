/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.Selected.{Deficit,DeficitRange} for
upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Oscillation
public import TetrominoDeposition.Sh.UprightExposure.Winners

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Graphical (Counts Clocks Time)
open Selected (deficit_radius deficit_radius_pos deficit_strict deficit_reader deficit_average)
open Meet (sample)

universe u

lemma least_cost {a t : ℝ} {X : AxisZ} {g : ℤ → ℝ} {q : ℝ} {J : Set ℤ}
    (hg : ∀ j, BestFrom (slab a t X) j (g j))
    (hq : ∃ j ∈ J, q = g j) (hu : ∀ j ∈ J, g j ≤ q) (v : ℝ) :
    IsLeast {x | ∃ p, slab a t X p ∧ p.start ∈ J ∧ x = cost v p} (v*t-q) := by
  have hd {p : History} (hp : slab a t X p) : cost v p = v*t-pay p := by
    have ht : p.duration = t := by
      rw [History.duration,hp.2.1,hp.2.2]
      exact add_sub_cancel_left a t
    rw [cost,ht]
  obtain ⟨j,hj,rfl⟩ := hq
  obtain ⟨p,hp,hp',he⟩ := (hg j).1
  refine ⟨⟨p,hp,hp'.symm ▸ hj,by rw [hd hp,he]⟩,?_⟩
  rintro _ ⟨p',hh,hh',rfl⟩
  rw [hd hh]
  exact sub_le_sub_left ((hg p'.start).2 ⟨p',hh,rfl,rfl⟩ |>.trans (hu _ hh')) _

theorem loss (paths : UprightPaths.{u}) (S : Scales) (g : ℝ → ℝ)
    (hs : S.Physical g) (hv : Speed.{u} g) (hm : FlatMoments.{u})
    (htail : FixedTails.{u} (g 0) S.B) (hpre : Preliminary.{u} S.B) :
    Loss.{u} S (g 0) := by
  obtain ⟨τ,U,t₀,hτ,hU,_,hexp⟩ := flat_exponential paths htail
  obtain ⟨c,D,t₁,hc,hD,ht₁,hgap⟩ := mean_gap paths hs hv htail hpre
  obtain ⟨C,hC,hosc⟩ := oscillation hm
  obtain ⟨d,rate,hd,hr,he⟩ := deficit_strict.{0} hτ (half_pos hc) hU
  refine ⟨min c d,D,deficit_radius c C,rate,max t₁ t₀,lt_min hc hd,hD,
    deficit_radius_pos hc hC,hr,ht₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hn f Q t ht X
  obtain ⟨ht',ht₀⟩ := max_le_iff.mp ht
  have ht₂ := hs.t₀_ge.trans (ht₁.trans ht')
  have hB := hs.pos t (zero_lt_one.trans_le ht₂)
  have hg := hgap Ω P N hn t ht'
  refine ⟨((hv.2.2.2 Ω P N hn).2 0).1 t 0,
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le).trans hg.1,hg.2,?_⟩
  intro a ha J hJ
  obtain ⟨i,hi⟩ := hJ.1
  obtain ⟨M,hM,hmatch⟩ := Meet.slab_sample paths (a+t) hn
  let G := reader (before a) (after (a+t))
  have mg : ∀ j, Measurable (G j) := reader_meas _ _
  have mf : Measurable (sample N) := (Meet.axis_meas hn).prodMap (Meet.axis_meas hn)
  let μ := (P.prod P).map (sample N)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have hh : ∀ᵐ w ∂P.prod P, ∀ j, BestFrom (slab a t (sample N w)) j (field M t 0 j w) ∧
      G j (sample N w) = field M t 0 j w := by
    filter_upwards [hmatch,Meet.axis_support hn] with w hw hreg j
    have hbest := matched_best ha hw.2 (close_end paths hw.1 (flat_best paths hw.1 t j))
    exact ⟨hbest,reader_eq hreg.1 hbest⟩
  have heq := hh.mono fun w hw j => (hw j).2
  have hiG (j : ℤ) : Integrable (G j) μ := by
    apply (integrable_map_measure (mg j).aestronglyMeasurable mf.aemeasurable).mpr
    exact (((hv.2.2.2 _ _ M hM).2 0).1 t j).congr (heq.mono fun _ h => (h j).symm)
  obtain ⟨Z,mz,hz,iz,q⟩ := deficit_reader (D := .mk a (a+t) univ) hJ mg
    (reader_local a t) hiG
  let L : AxisZ → ℝ := fun Y => g 0*t-Z Y
  refine ⟨L,measurable_const.sub mz,fun Y W hy hw h => congrArg (fun z => g 0*t-z)
    (hz Y W hy hw h),?_,?_⟩
  · filter_upwards [hh] with w hw
    exact least_cost (g := fun j => G j (sample N w)) (fun j => (hw j).2.symm ▸ (hw j).1)
      (q _).1 (q _).2 _
  have hav : c * S.B t ≤ g 0*t - (∫ Y, G i Y ∂μ) := by
    have he' : (fun w => G i (sample N w)) =ᵐ[P.prod P]
        field (fun w => Graphical.shift i (M w)) t 0 0 := by
      filter_upwards [heq,field_shift hM i 0 t] with w hw h
      rw [zero_add] at h
      exact (hw i).trans h.symm
    unfold μ
    rw [integral_map mf.aemeasurable (mg i).aestronglyMeasurable,integral_congr_ae he']
    exact (hgap _ _ _ (shifted hM i) t ht').1
  have ha' := deficit_average hc hC hB (hosc _ _ _ hM t ht₂ _ mf G mg heq)
    hJ hi (hiG i) iz (fun Y => (q Y).1) hav
  have hw : ∀ j ∈ J, ∀ k ∈ J, |(j:ℝ)-k| ≤ 2*(S.B t)^2 := by
    intro j hj k hk
    refine (hJ.2.2.2 _ hj _ hk).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact (min_le_left _ _).trans (by norm_num)
  have hb := hexp _ _ M hM t ht₀ hB J hJ.1 hw (Z ∘ sample N) (mz.comp mf).aemeasurable
    (heq.mono fun w h => by
      simp only [comp_apply,← h]
      exact q _)
  have hl : Integrable (fun Y => Real.exp (τ*|L Y/S.B t|)) μ ∧
      (∫ Y, Real.exp (τ*|L Y/S.B t|) ∂μ) ≤ U := by
    simp only [L,abs_div,abs_of_pos hB,abs_sub_comm (g 0*t),← mul_div_assoc]
    have m : Measurable (fun Y => Real.exp (τ * |Z Y-g 0*t|/S.B t)) := by fun_prop
    unfold μ
    rw [integrable_map_measure m.aestronglyMeasurable mf.aemeasurable,
      integral_map mf.aemeasurable m.aestronglyMeasurable]
    exact hb
  obtain ⟨h₁,h₂⟩ := he (((integrable_const _).sub iz).div_const _) ha' hl.1 hl.2
  have hQ : Q.prod Q = μ := Meet.axis_law hn
  rw [hQ]
  simp only [mul_div_assoc]
  exact ⟨h₁,h₂.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))⟩

end TetrominoDeposition.Sh.Upright.Trace
