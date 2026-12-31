/- Le Chen. B2–B4. Counting the contributing cells, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Integrals

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

open Vacancy

variable {S : Scales} {C₀ c₀ C₅ P₅ ε L : ℝ} {d : Data} {m : Counts}

/-- The same large-size threshold suffices for counting, truncation and
the comparison with the rerouting allowance. -/
lemma growth (hP : 0 < P₅) (he : 0 < ε) :
    ∃ r : ℝ, ∀ n ≥ r, let R := Real.log (2+n)^P₅
      1 ≤ R ∧ 5*R+5 ≤ Real.log (2+n)^(P₅+1) ∧ 16*(R+2)^2+2 ≤ n^ε := by
  have ht : Tendsto (fun n : ℝ => 2+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h := ((isLittleO_log_rpow_rpow_atTop (P₅*2) he).comp_tendsto ht).bound
    (show 0 < (146 * (3:ℝ)^ε)⁻¹ by positivity)
  apply eventually_atTop.mp
  filter_upwards [h, logThreshold 10, eventually_ge_atTop (1:ℝ)] with n hn hl hs
  have hl' : 0 < Real.log (2+n) := by linarith
  have hR := Real.one_le_rpow (show 1 ≤ Real.log (2+n) by linarith) hP.le
  refine ⟨hR,?_,?_⟩
  · rw [Real.rpow_add hl', Real.rpow_one]
    nlinarith
  · simp only [Function.comp, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      Real.rpow_mul hl'.le, Real.rpow_two] at hn
    calc 16*(Real.log (2+n)^P₅+2)^2+2 ≤ 146 * (Real.log (2+n)^P₅)^2 := by nlinarith
         _ ≤ 146 * ((146 * (3:ℝ)^ε)⁻¹ * (3*n)^ε) := by
           refine mul_le_mul_of_nonneg_left (hn.trans ?_) (by norm_num)
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
             (by linarith) he.le) (by positivity)
         _ = n^ε := by
           rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
           have : 0 < (3:ℝ)^ε := by positivity
           field_simp

lemma slack_le (hd : d.Allowed S C₀ c₀) (hP : 0 < P₅)
    (h : 5*Real.log (2+d.n)^P₅+5 ≤ Real.log (2+d.n)^(P₅+1)) :
    5*Real.log (2+d.n)^P₅+5 ≤ slack d (P₅+1) := by
  exact h.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith [hd.1]))
    (Real.log_le_log (by linarith [hd.1]) (add_le_add_right hd.2.1 2)) (by positivity))

lemma counted (hR : 1 ≤ Real.log (2+d.n)^P₅) {o : Cut} (hw : d.WitnessEvent m C₅ P₅) (ho : d.contributes m o)
    (h : 5*Real.log (2+d.n)^P₅+5 ≤ slack d (P₅+1)) :
    cell o ∈ d.pairs (P₅+1) m := by
  obtain ⟨_,p,q,hp,hq,ha⟩ := (hw.2 o ho).1
  rw [face_eq d ho.1.1] at hp hq ha
  refine ⟨o.1,⟨Int.floor_le _,Int.lt_floor_add_one _⟩,ho.1,true,p,q,
    throughNear hp h,throughNear hq h,hp.2.1,?_,ha⟩
  change |(q.site (atLayer d o.1 true) : ℝ) - o.2| ≤ slack d (P₅+1)
  rw [hq.2.1]
  push_cast
  rw [add_sub_cancel_left,abs_one]
  linarith only [h,hR]

lemma mass_counted (hx : AnchorVacancyBounds) (hd : d.Allowed S C₀ c₀) (hm : good m)
    (hw : d.WitnessEvent m C₅ P₅) (hi : Integrable (d.weight m) (cuts 1 d.T))
    (hf : (d.pairs (P₅+1) m).Finite)
    (hR : 1 ≤ Real.log (2+d.n)^P₅) (h : 5*Real.log (2+d.n)^P₅+5 ≤ slack d (P₅+1)) :
    d.mass m univ ≤ (16*(Real.log (2+d.n)^P₅+2)^2+2) * d.count (P₅+1) m := by
  let K := 16*(Real.log (2+d.n)^P₅+2)^2+2
  have hk : 0 ≤ K := by unfold K; positivity
  have hν : Measure.count (d.pairs (P₅+1) m) ≠ ⊤ := by
    rw [← hf.coe_toFinset, Measure.count_apply_finset]
    finiteness
  have hcut := cuts_counted (α := 1) (N := (d.T : ℝ)) (S := d.pairs (P₅+1) m)
    (f := fun o => ENNReal.ofReal (d.weight m o)) (c := ENNReal.ofReal K) (by
      filter_upwards [fresh hm d] with o ho
      intro hz
      have hc : d.contributes m o := ⟨ho.1,ho.2,lt_of_not_ge fun ht =>
        hz (ENNReal.ofReal_eq_zero.mpr ht)⟩
      exact ⟨ENNReal.ofReal_le_ofReal (witnessAt hx hd hm hw.1 hR hc).1,counted hR hw hc h⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (weight_nonneg d m)),
    ENNReal.ofReal_one,one_mul] at hcut
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hcut
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk,
    ENNReal.toReal_ofReal (integral_nonneg (weight_nonneg d m))] at hh
  rwa [Data.mass,Measure.restrict_univ]

lemma mass_zero {U : Set Cut} (hm : good m) (hu : MeasurableSet U)
    (h : ∀ o ∈ U, d.contributes m o → False) : d.mass m U = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hu,ae_restrict_of_ae (fresh hm d)] with o ho hf
  exact le_antisymm (le_of_not_gt fun hp => h o ho ⟨hf.1,hf.2,hp⟩) (weight_nonneg d m o)

lemma loss_zero (cap : CapReaders) (hd : d.Allowed S C₀ c₀) (hm : good m)
    (hw : d.WitnessEvent m C₅ P₅) (hL : 0 < L) (h : 5*Real.log (2+d.n)^P₅+5 ≤ L) :
    d.loss m L = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [fresh hm d] with o ho
  rcases lt_or_ge 0 (d.weight m o) with hp|hp
  · exact sub_eq_zero.mpr ((hw.2 o ⟨ho.1,ho.2,hp⟩).2 L h).symm
  · have hh := removed_range cap hd hm hL ho.1
    exact le_antisymm (hh.2.trans hp) hh.1

end TetrominoDeposition.Sh.Cuts.Parts
