/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Sections (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsTarget
public import TetrominoDeposition.Exchange.TimesBulk

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma shuffle (μ ν : Measure Cut) [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (fun z : (Cut × Cut) × Ω × Ω' => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (P.prod Q)) ((μ.prod P).prod (ν.prod Q)) := by
  have a := measurePreserving_prodAssoc μ ν (P.prod Q)
  have b := (measurePreserving_prodAssoc ν P Q).symm MeasurableEquiv.prodAssoc
  have c := (Measure.measurePreserving_swap (μ := ν) (ν := P)).prod (MeasurePreserving.id Q)
  have d := measurePreserving_prodAssoc P ν Q
  have e := (measurePreserving_prodAssoc μ P (ν.prod Q)).symm MeasurableEquiv.prodAssoc
  exact e.comp (((MeasurePreserving.id μ).prod (d.comp (c.comp b))).comp a)

lemma section_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Set (X × Ω)}
    {U : Set X} {K : ℝ} (hF : MeasurableSet F) (hU : MeasurableSet U) (hs : F ⊆ U ×ˢ univ)
    (hp : ∀ x ∈ U, P.real {ω | (x,ω) ∈ F} ≤ K) :
    μ.prod P F ≤ ENNReal.ofReal K * μ U := by
  rw [Measure.prod_apply hF,← setLIntegral_const,← lintegral_indicator hU]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      ((measureReal_nonneg (μ := P)).trans (hp x hx))).2 (hp x hx)
  · have he : Prod.mk x ⁻¹' F = ∅ := eq_empty_of_forall_notMem fun _ h => hx (hs h).1
    rw [he,measure_empty]
    exact bot_le

lemma volume_le {S : Scales} {ρ ζ : ℝ} {d : Data} (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) :
    cuts 1 d.H (bulk d.n d.H ρ) ≤ ENNReal.ofReal (3 * d.n^(6 : ℝ)) := by
  have hn := hd.1.1
  have hn' : 0 < d.n := zero_lt_one.trans_le hn
  have ht : (d.H : ℝ) ≤ d.n^(2 : ℝ) := hd.2.1.1.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hb : 1 ≤ d.n ^ (4 : ℝ) := Real.one_le_rpow hn (by norm_num)
  calc _ ≤ cuts 1 d.H {o | |(o.2 : ℝ)| ≤ d.n^(4 : ℝ)} :=
            measure_mono fun o (ho : o ∈ bulk d.n d.H ρ) => ho.2.2
       _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal d.H * ENNReal.ofReal (2*d.n^(4 : ℝ)+1) :=
            cuts_sites (by positivity)
       _ ≤ _ := by
            rw [ENNReal.ofReal_one,one_mul,← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ d.n^(2 : ℝ) * (3*d.n^(4 : ℝ)) := by gcongr; linarith
                 _ = _ := by rw [mul_left_comm,← Real.rpow_add hn']; norm_num

variable {S : Scales} {d l : Data} {ρ ζ K : ℝ}

lemma raw_single (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) {F : Set (Cut × Ω)}
    (hf : Rare ρ K d P F) :
    (cuts 1 d.H).prod P F ≤ ENNReal.ofReal (K*d.n^(-20 : ℝ)) *
      ENNReal.ofReal (3*d.n^(6 : ℝ)) :=
  (section_le hf.1 (bulk_meas _ _ _) hf.2.1 hf.2.2).trans
    (mul_le_mul_right (volume_le hd hz) _)

lemma raw_double (hd : Regime S ρ ζ d) (hl : Regime S ρ ζ l) (hz : ζ ≤ 1)
    (he : l.n = d.n) {F : Set ((Cut × Ω) × (Cut × Ω'))} (hf : MeasurableSet F)
    (hs : F ⊆ (bulk d.n d.H ρ ×ˢ univ) ×ˢ (bulk l.n l.H ρ ×ˢ univ))
    (hp : ∀ o ∈ bulk d.n d.H ρ, ∀ o' ∈ bulk l.n l.H ρ,
       (P.prod Q).real {z | ((o,z.1),(o',z.2)) ∈ F} ≤ K * d.n^(-20 : ℝ)) :
    ((cuts 1 d.H).prod P).prod ((cuts 1 l.H).prod Q) F ≤
      ENNReal.ofReal (K * d.n^(-20 : ℝ)) * (ENNReal.ofReal (3*d.n^(6 : ℝ)))^2 := by
  have hm := shuffle (P := P) (Q := Q) (cuts 1 d.H) (cuts 1 l.H)
  rw [← hm.measure_preimage hf.nullMeasurableSet]
  refine (section_le (K := K*d.n^(-20 : ℝ)) (hm.measurable hf)
    ((bulk_meas d.n d.H ρ).prod (bulk_meas l.n l.H ρ)) ?_ ?_).trans ?_
  · exact fun _ h => ⟨⟨(hs h).1.1,(hs h).2.1⟩,mem_univ _⟩
  · exact fun o ho => hp _ ho.1 _ ho.2
  · rw [Measure.prod_prod,sq]
    have hh := volume_le hl hz
    exact mul_le_mul_right (mul_le_mul' (volume_le hd hz)
      (hh.trans_eq (by rw [he]))) _

end TetrominoDeposition.Sh.Upright.Refill.First
