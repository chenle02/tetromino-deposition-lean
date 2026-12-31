/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Integrate over counted cells. Early and
removed contributions vanish on separate events. Adapted from Sh.CutMass.{Witness,Cells}.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSupport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

lemma logThreshold (r : ℝ) : ∀ᶠ n : ℝ in atTop, r ≤ Real.log (2+n) :=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).eventually_ge_atTop r

lemma growth (hP : 0 < P₅) (he : 0 < ε) :
    ∃ r : ℝ, ∀ n ≥ r, let R := Real.log (2+n)^P₅
      1 ≤ R ∧ 5*R+5 ≤ Real.log (2+n)^(P₅+1) ∧ 16*(4+R)^2+2 ≤ n^ε := by
  have ht : Tendsto (fun n : ℝ => 2+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h := ((isLittleO_log_rpow_rpow_atTop (P₅*2) he).comp_tendsto ht).bound
    (show 0 < (402 * (3:ℝ)^ε)⁻¹ by positivity)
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
    calc 16*(4+Real.log (2+n)^P₅)^2+2 ≤ 402 * (Real.log (2+n)^P₅)^2 := by nlinarith
         _ ≤ 402 * ((402 * (3:ℝ)^ε)⁻¹ * (3*n)^ε) := by
           refine mul_le_mul_of_nonneg_left (hn.trans ?_) (by norm_num)
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
             (by linarith) he.le) (by positivity)
         _ = n^ε := by
           rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
           have : 0 < (3:ℝ)^ε := by positivity
           field_simp

lemma fresh (hm : good m) (hd : d.Allowed S C₀ c₀) :
    ∀ᵐ o ∂cuts 1 d.H, (d.atCut m o).Quiet := by
  filter_upwards [Exchange.Weights.cut_ae hm 1 d.H] with o ho
  exact ⟨hm,⟨ho.1,ho.2.1⟩,fun i => (hd.2.2.2.2.2 i).1,ho.2.2⟩

lemma counted (rd : Readers) (hD : 1 ≤ D₀) (hw : d.Simultaneous m C₅ P₅ D₀)
    (ho : (d.atCut m o).Quiet) (hp : 0 < d.weight m o) :
    d.weight m o ≤ 16*(4+Real.log (2+d.n)^P₅)^2+2 ∧
      Exchange.cell o ∈ d.pairs (d.slack D₀) m := by
  obtain ⟨_,hx,hy,_,_,hc⟩ := (hw.2 o ho).2 hp
  exact ⟨add_le_add hx hy,rd.2 d D₀ hD m ho.1 _ _ (hc _ le_rfl)⟩

lemma mass_counted (rd : Readers) (hD : 1 ≤ D₀) (hw : d.Simultaneous m C₅ P₅ D₀)
    (hd : d.Allowed S C₀ c₀) (hm : good m) (hi : Integrable (d.weight m) (cuts 1 d.H)) :
    d.mass m univ ≤ (16*(4+Real.log (2+d.n)^P₅)^2+2) * d.count D₀ m := by
  let K := 16*(4+Real.log (2+d.n)^P₅)^2+2
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨_,_,hf⟩ := rd.1 d (d.slack D₀)
  have hν : Measure.count (d.pairs (d.slack D₀) m) ≠ ⊤ := by
    rw [← (hf m hm).1.coe_toFinset, Measure.count_apply_finset]
    finiteness
  have hcut := Exchange.cuts_counted (α := 1) (N := (d.H : ℝ)) (S := d.pairs (d.slack D₀) m)
    (f := fun o => ENNReal.ofReal (d.weight m o)) (c := ENNReal.ofReal K) (by
      filter_upwards [fresh hm hd] with o ho
      intro hz
      have hh := counted rd hD hw ho (ENNReal.ofReal_ne_zero_iff.mp hz)
      exact ⟨ENNReal.ofReal_le_ofReal hh.1,hh.2⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (weight_nonneg d m)),
    ENNReal.ofReal_one,one_mul] at hcut
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hcut
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk,
    ENNReal.toReal_ofReal (integral_nonneg (weight_nonneg d m))] at hh
  rwa [Data.mass,Measure.restrict_univ]

lemma mass_zero {V : Set Cut} (hm : good m) (hd : d.Allowed S C₀ c₀)
    (hv : MeasurableSet V) (h : ∀ o ∈ V, (d.atCut m o).Quiet → 0 < d.weight m o → False) :
    d.mass m V = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hv,ae_restrict_of_ae (fresh hm hd)] with o ho hf
  exact le_antisymm (le_of_not_gt (h o ho hf)) (weight_nonneg d m o)

lemma early_zero (rd : Readers) (hD : 1 ≤ D₀) (hw : d.Simultaneous m C₅ P₅ D₀)
    (hd : d.Allowed S C₀ c₀) (hm : good m) (he : ¬ d.early D₀ ε m) :
    d.mass m {o | o.1 ≤ d.n^(1-ε)} = 0 := by
  refine mass_zero hm hd (measurableSet_le measurable_fst measurable_const) ?_
  intro o ho hq hp
  exact he ⟨_,(counted rd hD hw hq hp).2,(Int.floor_le _).trans ho⟩

lemma loss_zero {s : Exchange.Sample Ω} {ω : Ω} {L : ℝ}
    (hr : s.Regular) (h : Reads s d m ω) (hw : d.Simultaneous m C₅ P₅ D₀)
    (hL : 0 < L) (hle : 5*Real.log (2+d.n)^P₅+5 ≤ L) : d.loss m L = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h.2.2,h.removed_range hr hL] with o ho hb
  rcases lt_or_ge 0 (d.weight m o) with hp|hp
  · exact sub_eq_zero.mpr (((hw.2 o ho.1).2 hp).2.2.2.2.1 L hle).symm
  · exact le_antisymm (hb.2.trans hp) hb.1

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
