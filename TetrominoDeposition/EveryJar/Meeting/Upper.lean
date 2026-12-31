/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. The stop and the two height
misses.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.Mass

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

namespace Reader

variable {t : Time} (R : Reader t)

private lemma all_wins_le (d : ℕ) (B : ℝ) (p : Draw) : R.wins d B p ≤ d := by
  refine le_trans ?_ (sum_share_le d (R.Z p.1.1))
  simp only [wins, win]
  apply tsum_le_tsum
  intro y
  dsimp only
  by_cases hs : p ∈ R.success B y
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs]
    exact bot_le

/-- A success has more than B repeats, so the two heights cannot both
lie in the closed interval. Use inclusion to charge the accelerated miss. -/
lemma wins_no_stop (d : ℕ) (a B : ℝ) {O D A : JarHistory} {E : Bits}
    (ho : good O.1) (ha : good A.1)
    (h : ∀ y, JarMarkedInclusion O A t y ∧
      (jarAncestor O.1 O.2 true t y = 0 → JarRepeatGain O D E A t y)) :
    R.wins d B ((O,D),E) ≤
      R.mass (miss t (Icc a (a+B))) O + R.mass (miss t (Icc a (a+B))) A := by
  simp only [wins, win, mass, ← tsum_add]
  apply tsum_le_tsum
  intro y
  dsimp only
  by_cases hs : ((O,D),E) ∈ R.success B y
  · rw [indicator_of_mem hs]
    by_cases hz : R.Z O y = 0
    · have h0 : jarAncestor O.1 O.2 true t y = 0 := by rwa [← R.Z_eq ho]
      have hA : R.Z A y = 0 := by
        rw [R.Z_eq ha]
        exact ((h y).1 true).2 (.inl h0)
      rw [ite_eq_left hz, ite_eq_left hA]
      refine le_trans (share_le_one d (R.Z O) y) ?_
      by_cases hout : jarMove y O ∈ miss t (Icc a (a+B))
      · rw [indicator_of_mem hout]
        exact le_add_right le_rfl
      have hout' : jarMove y A ∈ miss t (Icc a (a+B)) := by
        rw [move_miss ha]
        rw [move_miss ho, not_not] at hout
        intro hin
        change B < (jarRepeats O D E t (R.trace O y).1 : ℝ) at hs
        rw [R.agrees O ho y] at hs
        have hg := ((h y).2 h0).2
        have hg' := Nat.cast_le (α := ℝ) |>.mpr hg
        rw [Nat.cast_add] at hg'
        linarith only [hg', hs, hout.1, hin.2]
      rw [indicator_of_mem hout']
      exact le_add_left le_rfl
    · rw [share_eq_zero d (R.Z O) y hz]
      exact bot_le
  · rw [indicator_of_notMem hs]
    exact bot_le

universe u

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks}

lemma upper (hd : JarDescendantLaw.{u}) (hc : JarCandidates.{u})
    (hs : JarStoppedLaw.{u}) (hl : JarRepeatLine.{u}) (hi : Inputs μ P N M)
    (δ : unitInterval) (d : ℕ) (a B : ℝ) :
    let Q := P.prod (fieldLaw δ)
    let W := fun p : Ω × TrialField => jarProposal (N p.1,M p.1) p.2
    let η := P {ω | (jarValue (N ω) (M ω) true t 0 : ℝ) ∉ Icc a (a+B)}
    (∫⁻ p, R.wins d B (W p) ∂Q) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal (192 * (δ:ℝ)^2 * t) + (η + 4 * η) := by
  intro Q W η
  let S := {p : Ω × TrialField | jarLineStopped δ t (N p.1,M p.1) p.2 = true}
  let A := fun p : Ω × TrialField => jarAccelerated δ t (N p.1,M p.1) p.2
  let F := R.mass (miss t (Icc a (a+B)))
  have hF : Measurable F := R.measurable_mass (measurableSet_miss _ _)
  obtain ⟨_, hS, hprob, hA, hcmp⟩ := hs μ δ t Ω P N M hi
  have hw : Measurable W := (hc.2.2.2.1 μ δ Ω P N M hi).measurable
  have hbound : ∀ᵐ p ∂Q, R.wins d B (W p) ≤
      S.indicator (fun _ => (d : ℝ≥0∞)) p + (F (W p).1.1 + F (A p)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hi.1).2,
      Measure.quasiMeasurePreserving_fst.ae (hl Ω P N hi.1)] with p hg hline
    by_cases stop : p ∈ S
    · rw [indicator_of_mem stop]
      exact le_add_right (R.all_wins_le d B (W p))
    have hno : jarLineStopped δ t (N p.1,M p.1) p.2 = false :=
      Bool.eq_false_iff.mpr stop
    refine le_add_left (R.wins_no_stop d a B
      (hc.1 _ hg (M p.1) (keepMask p.2) true).1
      (hc.1 _ hg (M p.1) (jarLineMask δ t (N p.1,M p.1) p.2) true).1 ?_)
    intro y
    have hy := hline t (M p.1) δ p.2 t le_rfl y
    exact ⟨hy.1, hy.2 hno⟩
  have hη : (∫⁻ ω, F (N ω,M ω) ∂P) = η := R.mass_int hd hi (measurableSet_miss _ _)
  have hstop : Q S ≤ ENNReal.ofReal (192 * (δ:ℝ)^2 * t) :=
    (ofReal_measureReal (μ := Q) (s := S)).symm.trans_le (ENNReal.ofReal_le_ofReal hprob)
  have hm : AEMeasurable (fun p => F (W p).1.1) Q := (hF.comp hw.fst.fst).aemeasurable
  have hm' : AEMeasurable (fun p => F (W p).1.1 + F (A p)) Q := hm.add (hF.comp_aemeasurable hA)
  refine (lintegral_mono_ae hbound).trans ?_
  rw [lintegral_add_right' _ hm', lintegral_indicator_const₀ hS,
    lintegral_add_left' hm]
  refine add_le_add (mul_le_mul_of_nonneg_left hstop (bot_le)) (add_le_add ?_ ?_)
  · exact ((ordinary_law hc.2.2.2.1 hi δ hF).trans hη).le
  · exact (hcmp F hF).trans_eq (congrArg (fun z => 4 * z) hη)

end Reader

end TetrominoDeposition.EveryJar.Meeting
