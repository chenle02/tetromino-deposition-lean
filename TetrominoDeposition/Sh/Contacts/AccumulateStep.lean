/-
Le Chen. T:sh-order. Integrated recurrence from the per-cut charge and dyadic
error bounds. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Accumulate
public import TetrominoDeposition.Sh.Contacts.Charge
public import TetrominoDeposition.Sh.Contacts.ReaderMark

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

/-- The successful charge is measurable after taking its expectation. -/
lemma mean_charge_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (U V : Sources) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ) :
    AEMeasurable (fun r : ℝ => ∫⁻ ω, charge (N ω) t U V a L R k X r ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := by
  obtain ⟨g,mg,hg⟩ := charge_reader hp hs t U V a L R k X
    (fun i => markedCuts_reader hp hs t U V a i R)
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  have hm : AEMeasurable (fun z : Ω × ℝ => charge (N z.1) t U V a L R k X z.2)
      (P.prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))) := by
    refine (mg.comp m).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2] with z hn
    exact hg _ hn z.2
  exact hm.lintegral_prod_left'

/-- The factor k+1 remains on successful replacements. For each dyadic
failure it is absorbed by the ordered moment identity at the new allowance. -/
lemma accumulate_step (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) {U V : Sources} (hU : U ≠ []) (hV : V ≠ [])
    (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ) (B : ℝ≥0∞) {K D c η x : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, weight (N ω) t U V a x k s ∂P) ≤
        B * (∫⁻ ω, charge (N ω) t U V a L R k X s ∂P) +
        ∑' j : ℕ, (if x ≤ D * 2^j then
          ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
            (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)) :
    moment P N t U V (k+1) x ≤
      (↑(k+1) : ℝ≥0∞) * B * ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) *
        moment P N t U V k X +
      Cell.FixedCount.tail (moment P N t U V (k+1)) K D c η x := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let G := fun (a : ℤ) (r : ℝ) => ∫⁻ ω, charge (N ω) t U V a L R k X r ∂P
  let F := fun (a : ℤ) (s : Time) => ∑' j : ℕ, (if x ≤ D * 2^j then
    ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
      (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)
  have hm (a : ℤ) : AEMeasurable (G a) μ := mean_charge_ae hp hs hc t U V a L R k X
  have bound (a : ℤ) : (∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
      ∫⁻ ω, weight (N ω) t U V a x k r.toNNReal ∂P) ≤
        B * (∫⁻ r, G a r ∂μ) + ∫⁻ r, F a r.toNNReal ∂μ := by
    rw [← lintegral_const_mul'' B (hm a), ← lintegral_add_left' ((hm a).const_mul B)]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have he := hstep a r.toNNReal (Real.toNNReal_pos.mpr hr.1)
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [Real.coe_toNNReal r hr.1.le] at he
    exact he
  have hbad := accumulate_bad hp hs hc t U V k (D := D) (c := c) (η := η) (x := x)
    hK (fun a s _ => F a s) (by
      intro a s _ _
      change (∫⁻ _ : Ω, F a s ∂P) ≤ F a s
      simp)
  simp only [lintegral_const, measure_univ, mul_one] at hbad
  rw [moment_succ hp hs hc]
  refine (mul_le_mul_right (tsum_le_tsum bound) _).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, mul_add]
  refine add_le_add ?_ hbad
  have hgood := charge_bound hp hs hc hU hV t L R k X
    (fun a i => markedCuts_reader hp hs t U V a i R)
  rw [mul_assoc (↑(k+1) : ℝ≥0∞) B, mul_assoc (↑(k+1) : ℝ≥0∞) (B * _), mul_assoc B]
  exact mul_le_mul_right (mul_le_mul_right hgood B) _

end TetrominoDeposition.Sh.Contacts
