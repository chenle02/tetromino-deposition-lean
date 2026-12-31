/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Law

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {d : Data} {S : Scales}

lemma cap_le {n : Counts} {o : Cut} {L : ℝ} (hL : 0 ≤ L) :
    Vacancy.capped n d.T d.A d.right o L ≤ 4 * L^2 := by
  let f := Vacancy.density n d.T d.A d.right o L
  let x := Vacancy.maximum n d.T d.A - Vacancy.maximum n d.T d.right
  let I := Icc (x-L) (x+L)
  have hm : MeasurableSet I := measurableSet_Icc
  have he : ∀ b ∉ I, f b = 0 := by
    intro b hb
    have hn : ¬ |b-x| ≤ L := by
      intro hh
      exact hb ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
    exact ite_eq_right fun h => hn h.1
  change (∫ b, f b) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  by_cases hi : IntegrableOn f I
  · have hfin : volume I < ⊤ := measure_Icc_lt_top
    calc _ ≤ ∫ _ in I, 2*L := by
            refine setIntegral_mono_on hi (integrableOn_const hfin.ne) hm ?_
            intro b _
            unfold f Vacancy.density Vacancy.cappedGain
            split
            · rw [two_mul]
              exact add_le_add (min_le_left _ _) (min_le_left _ _)
            · positivity
         _ = 4 * L^2 := by
            rw [setIntegral_const,smul_eq_mul]
            simp only [I,Real.volume_real_Icc_of_le (show x-L ≤ x+L by linarith)]
            ring
  · rw [integral_undef hi]; positivity

lemma domination [IsProbabilityMeasure P] (hN : Clocks P N) (h : AnchorVacancyLaws.{u}) (hd : d.Allowed S 4 (1/4))
    {E : Set Ω} {C b L M : ℝ} (he : MeasurableSet E)
    (hw : ∀ ω ∈ E, good (N ω) ∧ d.WitnessEvent (N ω) C b)
    (hl : 5*cap b d.n+5 ≤ L) (hk : 0 ≤ L) (hm : 4*L^2+2 ≤ M) :
    (mass P N d).restrict (univ ×ˢ E) ≤ ENNReal.ofReal M • ((cuts 1 d.T).prod P) := by
  have hs : Separated d.A d.right := fun i _ => (hd.2.2.2.2.2 i).1
  have ht : 0 < d.T := NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (hd.1.trans hd.2.1))
  let μ := (cuts 1 d.T).prod P
  let U : Set (Cut × Ω) := univ ×ˢ E
  have hu : MeasurableSet U := MeasurableSet.univ.prod he
  have hw' : ∀ᵐ x ∂μ, x ∈ U → ENNReal.ofReal (d.weight (N x.2) x.1) ≤ ENNReal.ofReal M := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.T),quiet hN d] with x ht' hq
    intro hx
    obtain ⟨hn,hx'⟩ := hw x.2 hx.2
    by_cases hp : 0 < d.weight (N x.2) x.1
    · have hy := ((h.2.1 _ ht _ _ hs).2 _ hn _ ht').2.2
      refine ENNReal.ofReal_le_ofReal ?_
      unfold Data.weight
      rw [← (hx'.2 x.1 ⟨ht',hq,hp⟩).2 L hl]
      exact (add_le_add (cap_le hk) hy).trans hm
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp)]
      exact bot_le
  refine Measure.le_iff.mpr fun s hs' => ?_
  rw [Measure.restrict_apply hs',mass,withDensity_apply _ (hs'.inter hu),smul_apply,
    smul_eq_mul]
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M) ?_) ?_
  · filter_upwards [ae_restrict_of_ae hw',ae_restrict_mem (hs'.inter hu)] with x hx h
    exact hx h.2
  · rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono inter_subset_left) _

end TetrominoDeposition.Sh.Refill
