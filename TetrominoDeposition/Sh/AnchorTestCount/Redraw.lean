/- Le Chen. Square A4, exterior kernel and simultaneous lower test. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.PatchLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

lemma redraw (hc : Clocks P N) : Redraw P N := by
  intro Q E hE
  obtain ⟨J,a,b,hab,hw⟩ := window_exists Q
  obtain ⟨hl,hfill⟩ := patch_law hc hw hab
  let H : Counts → ℝ≥0∞ := E.indicator (fun _ => 1)
  have mh : Measurable H := measurable_const.indicator hE
  let K := fun m : Counts => ∫⁻ y, H (patch J a b m (N y)) ∂P
  have mk : Measurable K := Measurable.lintegral_prod_right' (ν := P)
    (show Measurable fun w : Counts × Ω => H (patch J a b w.1 (N w.2)) from
      mh.comp ((patch_meas J a b).comp (measurable_fst.prodMk (hc.1.comp measurable_snd))))
  refine ⟨K ∘ N,mk.comp hc.1,⟨K,mk,rfl,?_⟩,?_,?_⟩
  · intro m n hm hn he
    exact lintegral_congr fun y => congrArg H (patch_off hw hm.1 hn.1 he)
  · rintro _ _ ⟨F,mf,rfl,hf⟩
    let R := replaceClocks N J a b
    have mr : Measurable R := replace_meas hc J a b
    calc
      _ = ∫⁻ w, F (N w.1) * H (R w) ∂P.prod P := by
        rw [lintegral_prod (fun w : Ω × Ω => F (N w.1) * H (R w)) (((mf.comp hc.1).comp measurable_fst).mul (mh.comp mr)).aemeasurable]
        refine lintegral_congr fun x => ?_
        exact (lintegral_const_mul (F (N x)) (show Measurable fun y => H (R (x,y)) from
          (mh.comp mr).comp (measurable_const.prodMk measurable_id))).symm
      _ = ∫⁻ w, F (R w) * H (R w) ∂P.prod P := by
        apply lintegral_congr_ae
        filter_upwards [hfill,Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2]
          with w hw' hg
        have h : F (N w.1) = F (R w) := hf _ _ hg hw'.1 fun i t ht => by
          unfold region at ht
          rw [hw'.2 i t,ite_eq_right ht]
        rw [h]
      _ = ∫⁻ m, F m * H m ∂(P.prod P).map R := (lintegral_map (mf.mul mh) mr).symm
      _ = _ := by
        rw [show (P.prod P).map R = P.map N from hl]
        exact lintegral_map (mf.mul mh) hc.1
  filter_upwards [Measure.ae_ae_of_ae_prod hfill] with w hw'
  intro A hA ha
  rw [← lintegral_indicator_one hA]
  apply lintegral_mono_ae
  filter_upwards [hw'] with y hy
  by_cases h : y ∈ A
  · obtain ⟨n,hn,hf⟩ := ha y h
    have he : patch J a b (N w) (N y) ∈ E := by
      change replaceClocks N J a b (w,y) ∈ E
      rw [← filled_unique hf hy]
      exact hn
    simp [H,h,he]
  · simp [h]

end TetrominoDeposition.Sh.AnchorTestCount
