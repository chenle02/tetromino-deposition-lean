/-
Le Chen. T:sh-order, I13e–g. D3. Sequential density bound with one independent seed per
box, shared across systems. No measurability of proposed points is needed. Book, Chapter 20.
Adapts Sh.AnchorCrossings.ComposeLaw.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ComposeRun
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Adds)

variable {I V ι : Type} {U : I → Clock → V → Points} {f : I → Clock → V → Clock}
  {s : List I} {X : Clock} {x y : I → V}

lemma run_congr (f : I → Clock → V → Clock) (X : Clock)
    (he : ∀ i ∈ s, x i = y i) : run f s X x = run f s X y := by
  induction s generalizing X with
  | nil => rfl
  | cons i l ih =>
    change run f l (f i X (x i)) x = run f l (f i X (y i)) y
    rw [he i List.mem_cons_self]
    exact ih _ fun j hj => he j (List.mem_cons_of_mem _ hj)

lemma good_congr (U : I → Clock → V → Points) (f : I → Clock → V → Clock) (X : Clock)
    (he : ∀ i ∈ s, x i = y i) : Good U f s X x ↔ Good U f s X y := by
  induction s generalizing X with
  | nil => rfl
  | cons i l ih =>
    rw [Good,Good,he i List.mem_cons_self,ih _ (fun j hj => he j (List.mem_cons_of_mem _ hj))]

variable [Fintype I] [MeasurableSpace V] {R : I → Region}
  {ν : Measure V} [IsProbabilityMeasure ν] {Θ : Measure (ι → Clock)} [IsProbabilityMeasure Θ]
  {B : ℝ≥0∞}

private def refresh (i : I) (x y : I → V) : I → V :=
  fun j => if j = i then y j else x j

/-- Use x i at the head of the list and replace that entry by an independent
copy for the tail. The proof pairs the seed vectors coordinate by coordinate. -/
private lemma refresh_law (ν : Measure V) [IsProbabilityMeasure ν] (i : I) :
    let ρ := Measure.pi fun _ : I => ν
    MeasurePreserving (fun w : (I → V) × (I → V) => (w.1 i, refresh i w.1 w.2))
      (ρ.prod ρ) (ν.prod ρ) := by
  let μ := fun _ : I => ν
  let d := fun _ : I => ν.prod ν
  let g (j : I) : V × V → V × V := if j = i then id else Prod.swap
  have hg (j : I) : MeasurePreserving (g j) (d j) (d j) := by
    by_cases h : j = i
    · rw [show g j = id from ite_eq_left h]
      exact MeasurePreserving.id _
    · rw [show g j = Prod.swap from ite_eq_right h]
      exact Measure.measurePreserving_swap
  have h := measurePreserving_arrowProdEquivProdArrow V V I μ μ
  have hp := h.comp ((measurePreserving_pi d d hg).comp h.symm)
  have he := ((measurePreserving_eval μ i).prod (MeasurePreserving.id (Measure.pi μ))).comp hp
  convert he using 1
  funext w
  apply Prod.ext
  · simp [g,comp_def,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
  · funext j
    by_cases hj : j = i <;>
      simp [g,refresh,comp_def,MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow,hj]

private lemma head_law (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ]
    (ν : Measure V) [IsProbabilityMeasure ν] (i : I) :
    let ρ := Measure.pi fun _ : I => ν
    MeasurePreserving (fun w : ((ι → Clock) × (I → V)) × (I → V) =>
      ((w.1.1,w.1.2 i),refresh i w.1.2 w.2)) ((Θ.prod ρ).prod ρ) ((Θ.prod ν).prod ρ) := by
  let ρ := Measure.pi fun _ : I => ν
  exact ((measurePreserving_prodAssoc Θ ν ρ).symm _).comp
    (((MeasurePreserving.id Θ).prod (refresh_law ν i)).comp (measurePreserving_prodAssoc Θ ρ ρ))

private lemma family_meas {A : Type} [MeasurableSpace A] {c : Clock → A → Clock}
    (hm : Measurable (uncurry c)) :
    Measurable (fun w : (ι → Clock) × A => fun j => c (w.1 j) w.2) := by
  refine Measurable.of_eval fun j => ?_
  have hp : Measurable (fun w : (ι → Clock) × A => (w.1 j,w.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  exact hm.comp hp

theorem law (hc : ∀ i, Change (R i) (U i) (f i))
    (hd : ∀ i, (Θ.prod ν).map (fun w j => f i (w.1 j) w.2) ≤ B • Θ)
    (ha : ∀ i, ∀ᵐ w ∂Θ.prod ν, ∀ j, Adds (U i (w.1 j) w.2) (w.1 j) (f i (w.1 j) w.2))
    (hs : s.Nodup) :
    (∀ᵐ w ∂Θ.prod (Measure.pi fun _ : I => ν), ∀ j, Good U f s (w.1 j) w.2) ∧
      (Θ.prod (Measure.pi fun _ : I => ν)).map (fun w j => run f s (w.1 j) w.2) ≤
        B^s.length • Θ := by
  let ρ := Measure.pi fun _ : I => ν
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  induction s with
  | nil =>
    refine ⟨.of_forall fun _ _ => trivial,?_⟩
    change (Θ.prod ρ).map Prod.fst ≤ _
    rw [Measure.map_fst_prod,measure_univ,one_smul,List.length_nil,pow_zero,one_smul]
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hs
    obtain ⟨hg,hd'⟩ := ih hl
    let F := fun w : (ι → Clock) × V => fun j => f i (w.1 j) w.2
    let G := fun w : (ι → Clock) × (I → V) => fun j => run f l (w.1 j) w.2
    let H := fun w : (ι → Clock) × (I → V) => fun j => run f (i :: l) (w.1 j) w.2
    let W := (Θ.prod ρ).prod ρ
    let T := fun w : ((ι → Clock) × (I → V)) × (I → V) =>
      ((w.1.1,w.1.2 i),refresh i w.1.2 w.2)
    let P := Prod.map F (id : (I → V) → I → V) ∘ T
    have hT : MeasurePreserving T W ((Θ.prod ν).prod ρ) := head_law Θ ν i
    have mF : Measurable F := family_meas (hc i).meas
    have mG : Measurable G := family_meas (run_meas (fun k => (hc k).meas) l)
    have mH : Measurable H := family_meas (run_meas (fun k => (hc k).meas) (i :: l))
    have mP : Measurable P := (mF.prodMap measurable_id).comp hT.measurable
    have hP : W.map P ≤ B • (Θ.prod ρ) := by
      rw [show P = Prod.map F id ∘ T from rfl,← Measure.map_map (mF.prodMap measurable_id)
        hT.measurable,hT.map_eq,← Measure.map_prod_map _ _ mF measurable_id,Measure.map_id,
        ← Measure.prod_smul_left]
      exact Measure.prod_mono (hd i) le_rfl
    have htail (u v : I → V) (j : I) (hj : j ∈ l) : refresh i u v j = u j :=
      ite_eq_right (show j ≠ i from fun he => hn (he ▸ hj))
    constructor
    · have hac : W.map P ≪ Θ.prod ρ :=
        (Measure.absolutelyContinuous_of_le hP).trans Measure.smul_absolutelyContinuous
      have hg' := ae_of_ae_map mP.aemeasurable (hac.ae_le hg)
      have ha' := hT.quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.ae (ha i))
      have h : ∀ᵐ w ∂W, ∀ j, Good U f (i :: l) (w.1.1 j) w.1.2 := by
        filter_upwards [ha',hg'] with w h₁ h₂ j
        exact ⟨h₁ j,(good_congr U f _ (htail w.1.2 w.2)).mp (h₂ j)⟩
      exact (Measure.ae_ae_of_ae_prod h).mono fun _ hw => hw.exists.choose_spec
    · have e : H ∘ Prod.fst = G ∘ P := by
        funext w j
        exact (run_congr f (f i (w.1.1 j) (w.1.2 i)) (htail w.1.2 w.2)).symm
      have hp : W.map Prod.fst = Θ.prod ρ := by
        unfold W
        rw [Measure.map_fst_prod,measure_univ,one_smul]
      change (Θ.prod ρ).map H ≤ _
      rw [← hp,Measure.map_map mH measurable_fst,e,← Measure.map_map mG mP]
      refine (Measure.map_mono hP mG).trans ?_
      rw [Measure.map_smul _ mG.aemeasurable,List.length_cons,pow_succ',← smul_smul]
      exact fun A => mul_le_mul_right (hd' A) B

end TetrominoDeposition.Sh.Upright.Crossing.Compose
