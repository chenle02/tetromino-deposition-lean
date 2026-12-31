/-
Le Chen. The density bound for one system gives it for all systems which share their
clocks on the strip. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LinesTarget
public import TetrominoDeposition.Shells.Lines.Records
public import TetrominoDeposition.Shells.Lines.Shared
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)

variable {ι V : Type} [Fintype ι] [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  {μ : Measure AxisZ} {ρ : Measure V} {Q : Region} {pts : Clock → V → Set (ℝ × Tag)}
  {c : Clock → V → Clock} {K : ℝ≥0∞}

/-- The change commutes with joining the strip to the exteriors. -/
theorem change_join (hc : Change Q pts c) {X X' Y Y' E : Clock} {x : V}
    (h₁ : Adds (pts X x) X X') (h₂ : Adds (pts Y x) Y (c Y x))
    (h₃ : Agree Q Y.1 X.1 ∧ AgreeOff Q Y.1 E.1) (h₄ : Agree Q Y'.1 X'.1 ∧ AgreeOff Q Y'.1 E.1) :
    c Y x = Y' := by
  refine Subtype.ext (launch_ext (c Y x).2 Y'.2 fun t z => ?_)
  rw [h₂.2,hc.reads Y X h₃.1 x]
  by_cases h : t ∈ Icc Q.lo Q.hi ∧ z.1 ∈ Q.sites
  · rw [h₃.1 t h.1 z h.2,h₄.1 t h.1 z h.2,h₁.2]
  · rw [h₃.2 t z h,h₄.2 t z h]
    refine or_iff_left fun hp => h ?_
    exact ⟨Ioo_subset_Icc_self ((hc.inside X x).2 _ hp).1,((hc.inside X x).2 _ hp).2⟩

/-- For all laws θ with image μ, one bound and one almost sure clause suffice. -/
theorem Coupled.change [IsProbabilityMeasure ρ] (hΘ : Coupled Θ μ Q) (hc : Change Q pts c)
    (hd : ∀ θ : Measure Clock, θ.map Subtype.val = μ → (θ.prod ρ).map (uncurry c) ≤ K • θ ∧
      ∀ᵐ w ∂θ.prod ρ, Adds (pts w.1 w.2) w.1 (c w.1 w.2)) :
    (∀ᵐ w ∂Θ.prod ρ, ∀ i, Adds (pts (w.1 i) w.2) (w.1 i) (c (w.1 i) w.2)) ∧
      (Θ.prod ρ).map (fun w i => c (w.1 i) w.2) ≤ K • Θ := by
  obtain ⟨θ,_,Y,_,ν,_,J,E,hθ,hJ,_,hm,he⟩ := hΘ.split
  obtain ⟨hd,ha⟩ := hd θ hθ
  -- joint space ((X,y),x)
  let R := (θ.prod ν).prod ρ
  let F : (Clock × Y) × V → Clock × Y := fun w => (c w.1.1 w.2,w.1.2)
  have hF : Measurable F :=
    (hc.meas.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hlaw : R.map F = ((θ.prod ρ).map (uncurry c)).prod ν := by
    have h₁ : MeasurePreserving (fun w : (Clock × Y) × V => ((w.1.1,w.2),w.1.2)) R
        ((θ.prod ρ).prod ν) :=
      ((measurePreserving_prodAssoc θ ρ ν).symm _).comp
        (((MeasurePreserving.id θ).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc θ ν ρ))
    have h₂ : F = Prod.map (uncurry c) id ∘ fun w : (Clock × Y) × V => ((w.1.1,w.2),w.1.2) := rfl
    rw [h₂,← Measure.map_map (hc.meas.prodMap measurable_id) h₁.measurable,h₁.map_eq,
      ← Measure.map_prod_map _ _ hc.meas measurable_id,Measure.map_id]
  have : IsProbabilityMeasure ((θ.prod ρ).map (uncurry c)) :=
    (Measure.isProbabilityMeasure_map_iff hc.meas.aemeasurable).mpr inferInstance
  have hle : R.map F ≤ K • θ.prod ν := by
    rw [hlaw]
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [FunLike.coe_smul,Pi.smul_apply,Measure.prod_apply_symm hs,Measure.prod_apply_symm hs,smul_eq_mul,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hs)]
    exact lintegral_mono fun y => hd _
  have hF' : R.map F ≪ θ.prod ν :=
    (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  have hj (i : ι) : Measurable (fun w => J w i) := (measurable_pi_apply i).comp hJ
  have hlj (i : ι) : (θ.prod ν).map (fun w => J w i) = θ := by
    refine clock_law ?_
    have h := hΘ.marginal i
    have hv : Measurable (fun Z : ι → Clock => (Z i).1) :=
      measurable_subtypeVal.comp (measurable_pi_apply i)
    rw [← hm,Measure.map_map hv hJ] at h
    rw [Measure.map_map measurable_subtypeVal (hj i),hθ]
    exact h
  have hadd : ∀ᵐ w ∂R, ∀ i, Adds (pts (J w.1 i) w.2) (J w.1 i) (c (J w.1 i) w.2) := by
    refine ae_all_iff.mpr fun i => ?_
    have h₁ : R.map (Prod.map (fun w => J w i) id) = θ.prod ρ := by
      rw [← Measure.map_prod_map _ _ (hj i) measurable_id,hlj,Measure.map_id]
    have h₂ := ha
    rw [← h₁] at h₂
    exact ae_of_ae_map ((hj i).prodMap measurable_id).aemeasurable h₂
  have hadd' : ∀ᵐ w ∂R, Adds (pts w.1.1 w.2) w.1.1 (c w.1.1 w.2) := by
    have h₁ : R.map (Prod.map Prod.fst id) = θ.prod ρ := by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_id,
        Measure.map_fst_prod,measure_univ,one_smul]
    have h₂ := ha
    rw [← h₁] at h₂
    exact ae_of_ae_map (measurable_fst.prodMap measurable_id).aemeasurable h₂
  have hfst {p : Clock × Y → Prop} (h : ∀ᵐ w ∂θ.prod ν, p w) : ∀ᵐ w ∂R, p w.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hout {p : Clock × Y → Prop} (h : ∀ᵐ w ∂θ.prod ν, p w) : ∀ᵐ w ∂R, p (F w) :=
    ae_of_ae_map hF.aemeasurable (hF'.ae_le h)
  have heq : (fun w : (Clock × Y) × V => fun i => c (J w.1 i) w.2) =ᵐ[R] J ∘ F := by
    filter_upwards [hadd,hadd',hfst he,hout he] with w h₁ h₂ h₃ h₄
    funext i
    exact change_join hc h₂ (h₁ i) (h₃ i) (h₄ i)
  have hg : Measurable (fun w : (ι → Clock) × V => fun i => c (w.1 i) w.2) :=
    Measurable.of_eval fun i => by
      have h : Measurable (fun w : (ι → Clock) × V => (w.1 i,w.2)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact hc.meas.comp h
  have hR : R.map (Prod.map J id) = Θ.prod ρ := by
    rw [← Measure.map_prod_map _ _ hJ measurable_id,hm,Measure.map_id]
  have hall : ∀ᵐ w ∂Θ.prod ρ, ∀ i, Adds (pts (w.1 i) w.2) (w.1 i) (c (w.1 i) w.2) := by
    refine ae_all_iff.mpr fun i => ?_
    have hi : Θ.map (fun Z => Z i) = θ := by
      rw [← hm,Measure.map_map (measurable_pi_apply i) hJ]
      exact hlj i
    have h₁ : (Θ.prod ρ).map (Prod.map (fun Z => Z i) id) = θ.prod ρ := by
      rw [← Measure.map_prod_map _ _ (measurable_pi_apply i) measurable_id,hi,Measure.map_id]
    have h₂ := ha
    rw [← h₁] at h₂
    exact ae_of_ae_map ((measurable_pi_apply i).prodMap measurable_id).aemeasurable h₂
  refine ⟨hall,?_⟩
  rw [← hR,Measure.map_map hg (hJ.prodMap measurable_id)]
  change R.map (fun w i => c (J w.1 i) w.2) ≤ _
  rw [Measure.map_congr heq,← Measure.map_map hJ hF,← hm,← Measure.map_smul]
  · exact Measure.map_mono hle hJ
  · exact hJ.aemeasurable

end TetrominoDeposition.Shells.Lines
