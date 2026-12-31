/- Le Chen. J1–J3. Control rejections after adding launches by the density bound and Markov's inequality. -/
module

public import TetrominoDeposition.Sh.Swap.Candidate
public import TetrominoDeposition.Exchange.Radii.Scarce

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

lemma trust_bound [IsProbabilityMeasure κ] (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M) (hc : ChangesAt t.B t.M t.n κ c C)
    (hj : j ∈ t.indices) (hp : 0 < p) (b : ℕ) :
    t.M.fresh (t.trust κ c p b j)ᶜ ≤
      (1 + ENNReal.ofReal (C / (p/2))) * (t.M.fresh.map values) (t.strips b j)ᶜ := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨⟨_,H⟩,hd⟩ := hc j hj
  let S := values ⁻¹' (t.strips b j)ᶜ
  let miss := uncurry (c j) ⁻¹' S
  let leak := Ordered.chance κ miss
  have hT : MeasurableSet (t.strips b j) := Radii.strips_meas hU.1 hg.1
  have hS : MeasurableSet S := hT.compl.preimage Radii.values_meas'
  have hmiss : MeasurableSet miss := hS.preimage H.meas
  have hi : (∫⁻ x, leak x ∂t.M.fresh) ≤ ENNReal.ofReal C * t.M.fresh S := by
    have h := hd S
    rw [Measure.map_apply H.meas hS,Measure.prod_apply hmiss] at h
    exact h
  have hq : 0 < p/2 := by positivity
  have hb := meas_ge_le_lintegral_div (μ := t.M.fresh)
    (Ordered.measurable_chance (ρ := κ) hmiss).aemeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have hs : (t.trust κ c p b j)ᶜ ⊆ S ∪ {x | ENNReal.ofReal (p/2) ≤ leak x} := by
    intro x hx
    by_cases hx' : x ∈ S
    · exact .inl hx'
    exact .inr (not_le.mp (show ¬ leak x ≤ ENNReal.ofReal (p/2) from
      fun h => hx ⟨not_not.mp hx',h⟩)).le
  apply (measure_mono hs).trans
  apply (measure_union_le _ _).trans
  rw [Measure.map_apply Radii.values_meas' hT.compl,add_mul,one_mul]
  apply add_le_add le_rfl
  refine hb.trans ((ENNReal.div_le_div_right hi _).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hq,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,div_eq_mul_inv]

lemma trust_extra [IsProbabilityMeasure κ] {η : ℝ} (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M) (hc : ChangesAt t.B t.M t.n κ c C)
    (hj : j ∈ t.indices) (hd : t.covers j) (hp : 0 < p) (hC : 0 < C)
    (hT : (t.M.fresh.map values).real (t.strips b j)ᶜ ≤ η / (1 + C/(p/2))) :
    Setting.Extra t.M j η (t.trust κ c p b j) := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  have hv : IsProbabilityMeasure (t.M.fresh.map values) :=
    (Measure.isProbabilityMeasure_map_iff Radii.values_meas'.aemeasurable).mpr hν
  obtain ⟨_,H⟩ := (hc j hj).1
  refine ⟨Radii.trusted_meas H.meas (Radii.strips_meas hU.1 hg.1),?_,
    fun _ _ hs => Radii.trusted_reads hd.1 H hs⟩
  have h := trust_bound hM hg hU hc hj hp b
  have ht := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht.trans (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hT)

lemma both {η : ℝ} {E F : Set (Clock × Clock)}
    (hE : Setting.Extra t.M j η E) (hF : Setting.Extra t.M j η F)
    [IsProbabilityMeasure t.M.fresh] :
    Setting.Extra t.M j (η + η) (E ∩ F) := by
  refine ⟨hE.1.inter hF.1,?_,fun x y h => and_congr (hE.2.2 x y h) (hF.2.2 x y h)⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hE.2.1 hF.2.1)

end Trial

end TetrominoDeposition.Sh.Swap
