/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Uniform fourth-power majorant from
reach and depth tails. Adapts Sh.CutMass.CrudeMoments. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSupport
public import TetrominoDeposition.Sh.UprightMassProofMoments
public import TetrominoDeposition.Mix.NearCuts.Moments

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

/-- The same constant works after either normalization. The hypothesis only
requires a measurable version, since cut readers agree on good clocks. -/
lemma of_tails {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ) (A : ℝ), 0 < A → AEStronglyMeasurable X P →
      (∀ y : ℝ, 0 ≤ y →
        P.real {ω | 10^12 * A * (1+y)^4 < ‖X ω‖} ≤ 300 * Real.exp (-2*y)) →
      NormBound P X p (C * A) := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨B,hB,h⟩ := Mix.NearCuts.moment_of_tails.{u} hp
  refine ⟨B^(1/p) * 10^12, by positivity, ?_⟩
  intro Ω _ P _ X A hA hX ht
  let K := (10:ℝ)^12 * A
  have hK : 0 < K := by unfold K; positivity
  have hi := h P (fun ω => ‖hX.mk X ω‖ₑ) K 1 hX.measurable_mk.eNorm hK le_rfl (by
    intro y hy
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (ht y hy)
    apply le_of_eq
    unfold Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω, ← ofReal_norm]
    rw [← not_le, ENNReal.ofReal_le_ofReal_iff (by positivity), not_le])
  have hZ : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal ((B^(1/p) * K)^p) := by
    rw [Real.mul_rpow (by positivity) hK.le, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hp'.ne',Real.rpow_one]
    rw [Real.one_rpow, mul_one] at hi
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hi
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω]
  have hn : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B^(1/p) * K) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp')
      ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hp'.le]
    exact Mix.NearCuts.lpSize_le (Z := fun ω => ‖X ω‖ₑ) hp (by positivity) hZ
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp').ne').mpr
    (hn.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm, mul_assoc _ ((10:ℝ)^12)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans
    (ENNReal.toReal_ofReal (by positivity)).le

lemma poly (U : PriceUnits) (cap : Witness.PriceCap) (tails : SizeTails.{u} S)
    (hc₀ : 2 ≤ C₀) (hc : 0 < c₀) (hp : 1 ≤ p) :
    OnRange.{u} S C₀ c₀ fun A _ _ P N d =>
      NormBound P (fun ω => d.mass (N ω) univ) p (A * d.n^(4*C₀)) := by
  obtain ⟨C,c,M,hC,hc',hM,hs⟩ := tails C₀ c₀ hc₀ hc
  obtain ⟨B,hB,h⟩ := of_tails.{u} hp
  let k := C+1+(C+2)/c
  have hk : 1 ≤ k := by unfold k; linarith [show 0 < (C+2)/c by positivity]
  have hk' : 0 < k := zero_lt_one.trans_le hk
  refine ⟨B*k^4,M,by positivity,hM,?_⟩
  intro d hd hd' Ω _ P _ N hN
  have ht := hd'.1.trans hd'.2.1
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨K,J,_,_,_,hs'⟩ := hs d hd hd'
  obtain ⟨s,hr,hm⟩ := read U hN hd'
  apply polynomial hd' (le_refl 4) (by positivity)
  rw [mul_assoc]
  refine h P _ _ (by positivity) (mass_meas U hN hd' univ) ?_
  intro y hy
  have hy' : 1 ≤ 1+y := by linarith
  let t := (C+2*y)/c
  have h0 : 0 < t := by unfold t; positivity
  refine le_trans (b := P.real {ω | C*d.H+t <
    max (K (N ω)+J (N ω)) (d.portSize (N ω))}) ?_
      ((hs' Ω P N hN t h0.le).trans ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hm] with ω hw
    intro hbad
    apply lt_of_not_ge
    intro hg
    let R := k*(d.H:ℝ)*(1+y)
    have hT : (d.H:ℝ) ≤ R := le_mul_of_one_le_right ht'.le
      (show 1 ≤ k*(1+y) from one_le_mul_of_one_le_of_one_le hk hy') |>.trans_eq
        (show (d.H:ℝ)*(k*(1+y)) = R by unfold R; ring)
    have hR : d.portSize (N ω) ≤ R := by
      refine (le_max_right _ _).trans (hg.trans ?_)
      calc
        _ ≤ C*d.H*(1+y) + (C+2)/c * (1+y) := by
          refine add_le_add (le_mul_of_one_le_right (by positivity) hy') ?_
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hc'.le
        _ ≤ C*d.H*(1+y) + (C+2)/c * d.H * (1+y) := by gcongr; exact le_mul_of_one_le_right (by positivity) ht
        _ ≤ R := by unfold R k; nlinarith [show 0 ≤ (d.H:ℝ)*(1+y) by positivity]
    have hb := (hw.mass_bound hr cap ht hT hR).2
    refine not_lt_of_ge (hb.trans ?_) hbad
    unfold R
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  · calc
      _ ≤ Real.exp C * Real.exp (-c*t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C]) (by positivity)
      _ = Real.exp (-2*y) := by
        rw [← Real.exp_add]
        congr 1
        unfold t
        field_simp
        ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
