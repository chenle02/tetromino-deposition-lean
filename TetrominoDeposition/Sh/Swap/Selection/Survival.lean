/- Le Chen. J3-C. Adapt Ordered.SelectionClosure to the full bulk measure. -/
module

public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Ordered.SelectionClosure
public import TetrominoDeposition.Ordered.Error

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

/-- The same deterministic list controls failure and signed mass. The
probability hypothesis concerns the filling law alone. -/
lemma pick_list {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
    {P : Measure Ω} {ν : Measure F} [IsProbabilityMeasure ν] {w : Weights Ω}
    {B : Blocks Ω F J b} {U : Set Ω} {K θ : ℝ}
    (hb : 0 < b) (hK : 0 < K) (ht : 1 < θ) (hk : (θ-1)*K ≤ 1/2)
    (hw : ∀ᵐ x ∂P, ∀ k, 0 ≤ (w x k).1 ∧ 0 ≤ (w x k).2)
    (hd : Integrable (signed w) P) (hm : Integrable (mass w) P)
    (h : BlockLaws P ν w B U K) :
    let m := weighted P w
    ∃ a : Fin J → Fin b, |∫ x, signed w x ∂P| ≤ m.real (stopped ν (B.select a))ᶜ ∧
      m.real (stopped ν (B.select a))ᶜ ≤ m.real Uᶜ + Real.exp (-((1-θ⁻¹)/4) * J) *
        (2 * m.real univ + θ ^ J * m.real Uᶜ) := by
  let m := weighted P w
  let _ : IsFiniteMeasure (weighted P w) := isFiniteMeasure_withDensity_ofReal hm.2
  obtain ⟨a, ha⟩ := h.select_discount m hb ht
  have hs := stopped_meas (h.select_fixed a)
  refine ⟨a, ?_, ?_⟩
  · rw [weighted_real hs.compl hw hm]
    exact failure_bound hs hw hd hm (cancel_stopped (h.select_fixed a) (h.select_nested a))
  · let t := (1 - θ⁻¹) / 4 * J
    have hc := split_failure hs.compl h.typical (h.score_int ht a Finset.univ m)
      (h.discount_int ht a m) (fun x => (B.score_bounds ν ht a Finset.univ x).1)
      (fun x => (B.discount_pos ht a x).le) (fun x h => B.score_mul a ht h) t
    have hv := h.survival ht hK hk a Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hv
    refine hc.trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)).trans ?_)
    have he : Real.exp t * Real.exp (-((1 - θ⁻¹)/2) * J) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [t]
      ring
    rw [← mul_assoc (Real.exp t), he, neg_mul]
    dsimp [t, m]
    exact le_of_eq (by ring)

lemma signed_bound {t : Trial} {J b : ℕ} {K θ S Z : ℝ} {U : Set Pairs}
    {B : Blocks Pairs (Clock × Clock) J b} (hM : t.M.Law) (hr : Regular t)
    (hb : 0 < b) (hK : 0 < K) (ht : 1 < θ) (hk : (θ-1)*K ≤ 1/2)
    (hz : 0 ≤ Z) (hu : t.mass Uᶜ ≤ ENNReal.ofReal Z)
    (hm : (∫ x, mass t.weights x ∂t.law) ≤ S^2)
    (h : BlockLaws t.law t.M.fresh t.weights B U K) :
    |∫ x, signed t.weights x ∂t.law| ≤ bulkError J θ S Z := by
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨a,hc,hf⟩ := pick_list hb hK ht hk hr.2.1 hr.2.2.2 hr.2.2.1 h
  have he : (weighted t.law t.weights).real Uᶜ ≤ Z := by
    rw [measureReal_def,weighted,withDensity_apply _ h.typical.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hz)
  have hs : (weighted t.law t.weights).real univ ≤ S^2 := by
    rw [weighted_real MeasurableSet.univ hr.2.1 hr.2.2.1,setIntegral_univ]
    exact hm
  exact hc.trans (hf.trans (add_le_add he (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans ht.le) J)))
    (Real.exp_pos _).le)))

end Supply

end TetrominoDeposition.Sh.Swap
