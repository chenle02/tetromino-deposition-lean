/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14. The mass of a rare event, by the crude bound
on the two weights. Book, Chapter 20. Follows Sh/Swap/{Bulk,Expense} of the square.
-/
module

public import TetrominoDeposition.Sh.UprightCreationTarget
public import TetrominoDeposition.Sh.UprightFirstProofWeights
public import TetrominoDeposition.Sh.Swap.Creation

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Exchange (Pairs System Cut)
open Shells.Variables (side)

/-- Two gains at most 4L, over an interval of length 8L, in units of 16. -/
lemma capped_range (s : System) {L : ℝ} (hL : 0 < L) :
    Windows.capped s L ∈ Icc 0 (4*L^2) := by
  let n := s.counts
  let r := s.rest.toNNReal
  let H := s.hor.toNNReal
  let l := uprightOffers s.list
  let d := Bar.deltaVal n Bar.edgeMarks H l
  let f := Bar.cappedInt Bar.stay Bar.move n Bar.edgeMarks r H l s.cut (4*L)
  let I := Icc (d - 4*L) (d + 4*L)
  have h4 : 0 < 4*L := by linarith
  have h0 (b : ℝ) : 0 ≤ f b := by
    change 0 ≤ Bar.cappedInt Bar.stay Bar.move n Bar.edgeMarks r H l s.cut (4*L) b
    unfold Bar.cappedInt
    split_ifs
    · exact add_nonneg (le_min h4.le (le_max_right _ _)) (le_min h4.le (le_max_right _ _))
    · exact le_rfl
  have hn (b : ℝ) : 0 ≤ I.indicator (fun _ => 2 * (4*L)) b :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hb (b : ℝ) : f b ≤ I.indicator (fun _ => 2 * (4*L)) b := by
    change Bar.cappedInt Bar.stay Bar.move n Bar.edgeMarks r H l s.cut (4*L) b ≤ _
    unfold Bar.cappedInt
    split_ifs with h
    · have hmem : b ∈ I := by
        change |b - d| ≤ 4*L at h
        rw [abs_le] at h
        exact ⟨by linarith,by linarith⟩
      rw [indicator_of_mem hmem,two_mul]
      exact add_le_add (min_le_left _ _) (min_le_left _ _)
    · exact hn b
  have hi : Integrable (I.indicator fun _ : ℝ => 2 * (4*L)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hu : (∫ b in Bar.priceSet Bar.move n Bar.edgeMarks r H l s.cut, f b) ≤ 64*L^2 := by
    refine (integral_mono_of_nonneg (.of_forall h0) hi.integrableOn (.of_forall hb)).trans ?_
    refine (setIntegral_le_integral hi (.of_forall hn)).trans_eq ?_
    rw [integral_indicator measurableSet_Icc,setIntegral_const,measureReal_def,
      Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    ring
  change (∫ b in Bar.priceSet Bar.move n Bar.edgeMarks r H l s.cut, f b) / 16 ∈ _
  exact ⟨div_nonneg (integral_nonneg h0) (by norm_num),by linarith⟩

lemma meeting_range (s : System) : Windows.meeting s ∈ Icc (0:ℝ) 2 := by
  unfold Windows.meeting Bar.meetCount
  split_ifs <;> norm_num

variable {t : Swap.Trial} {τ : Measure Cut} {K : ℝ}

/-- Λ is at most a power of the cap, for every pair. -/
lemma crude (x : Pairs) : Ordered.mass (weights t) x ≤ (4*t.L^2+2)^2 := by
  have hs (k : Bool) : 0 ≤ (weights t x k).1 + (weights t x k).2 ∧
      (weights t x k).1 + (weights t x k).2 ≤ 4*t.L^2+2 := by
    have h3 := capped_range (original t x k) (cap_pos (t := t))
    have h4 := meeting_range (original t x k)
    exact ⟨add_nonneg h3.1 h4.1,add_le_add h3.2 h4.2⟩
  rw [sq (4*t.L^2+2)]
  exact mul_le_mul (hs false).2 (hs true).2 (hs true).1 (by positivity)

lemma mass_le [IsProbabilityMeasure τ] (hM : t.M.Law)
    (he : t.volume = t.scale • τ) (E : Set Pairs) :
    mass t E ≤ t.scale * t.scale * (ENNReal.ofReal ((4*t.L^2+2)^2) *
      Ordered.jointLaw τ t.M.μ E) := by
  have hm := hM.1
  have e : t.law = (t.scale * t.scale) • Ordered.jointLaw τ t.M.μ := by
    unfold Swap.Trial.law Ordered.jointLaw
    rw [he,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_smul_left]
  rw [mass,e,Measure.restrict_smul,lintegral_smul_measure]
  apply mul_le_mul_right
  rw [← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (crude x)

lemma cost [IsProbabilityMeasure τ] (hM : t.M.Law)
    (hn : 1 ≤ (t.n:ℝ)) (hL : 1 ≤ t.L) (hu : t.L ≤ 3*t.n)
    (he : t.volume = t.scale • τ) (hs : t.scale ≤ ENNReal.ofReal (3*(t.n:ℝ)^(11/2:ℝ)))
    (hk : 0 < K) {E : Set Pairs}
    (hE : (Ordered.jointLaw τ t.M.μ).real E ≤ K * (t.n:ℝ)^(-19:ℝ)) :
    mass t E ≤ ENNReal.ofReal (12996*K * (t.n:ℝ)^(-4:ℝ)) := by
  have hm := hM.1
  have ht : Ordered.jointLaw τ t.M.μ E ≤ ENNReal.ofReal (K * (t.n:ℝ)^(-19:ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Ordered.jointLaw τ t.M.μ) E)]
    exact ENNReal.ofReal_le_ofReal hE
  apply (mass_le hM he E).trans
  refine (mul_le_mul' (mul_le_mul' hs hs) (mul_le_mul' le_rfl ht)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Swap.Trial.expense hn hL hu hk)

end TetrominoDeposition.Sh.Upright.Matching
