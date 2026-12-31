/-
Le Chen. Count moments. The change of origin from the physical coordinates to those of
the count, the origins that can be counted, and the sum over the scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsSum
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.AxisShift.Quiet
public import TetrominoDeposition.Shells.ClockLaw.Closure

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count PriceSample Early Sizes
open Shells.Variables (Scales indices radius)
open Cell (AxisZ)
open Graphical (Counts Time)

/-- The clocks seen from the time -T have the same law. -/
lemma shifted.{u} {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (hN : MarkedClocks α P N B)
    (T : Time) : ∃ X : Ω × Ω → AxisZ,
      MeasurePreserving X (P.prod P)
        ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) ∧
      ∀ᵐ w ∂P.prod P, RegularAxis (X w) ∧
        Rel (T:ℝ) 0 (axis (Cell.stored N B w.1) (N w.2) (B w.2)) (X w) ∧
        ∀ r : ℚ, ∀ k, ¬ Launch (axis (Cell.stored N B w.1) (N w.2) (B w.2)) (-(T-r)) k := by
  obtain ⟨C,-,hC,hP⟩ := axisShift.{u}
  obtain ⟨h1,h2⟩ := hP α Ω P N B hN (-(T:ℝ)) 0
  have hs := Cell.stored_meas hN
  have hf : MeasurePreserving (Cell.stored N B) P (P.map (Cell.stored N B)) := ⟨hs,rfl⟩
  have : IsProbabilityMeasure (P.map (Cell.stored N B)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  refine ⟨_,h1.comp (hf.prod hf),?_⟩
  have hq : ∀ᵐ w ∂P.prod P, ∀ r : ℚ,
      RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) w) ∧
        ∀ k, ¬ Launch (Prod.map (Cell.stored N B) (Cell.stored N B) w) (-((T:ℝ)-r)) k :=
    ae_all_iff.mpr fun r => AxisShift.quiet_pair hN _
  filter_upwards [hq,h2] with w hw h
  refine ⟨(hC _ _ _ (hw 0).1).1,fun t i e => ?_,fun r => (hw r).2⟩
  have h3 := h (t+T) i e
  rw [add_neg_cancel_right] at h3
  exact h3

/-- Every origin of the box can be used at every scale. -/
lemma placed_box {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) {ζ D e Cs c J : ℝ} {n : ℕ}
    (hs : Sized S ζ D e Cs c J n) (he : 0 ≤ e) {l : Ordered.Offers} (hj : |(l.j:ℝ)| ≤ 2*n)
    (hl : ∀ k, |(l.site k:ℝ)| ≤ 2*n) {q : ℤ × ℤ}
    (hq : q ∈ pairBox ((n:ℝ)^(1/2:ℝ)) ((n:ℝ)^(1+ζ)) ((Cs+1)*(n:ℝ)^(1+ζ))) :
    Placed S (indices (e/2) e n) ((n:ℝ)^(4:ℝ)) ((n:ℝ)^(1+ζ)) (lg ζ n^D) (lg ζ n^D)
      q.1 q.2 (lists l) := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pairBox.mp hq
  have hn0 : (0:ℝ) < n := one_pos.trans_le hs.one
  have hB (j : ℕ) (hj : j ∈ indices (e/2) e n) :
      lg ζ n^D ≤ S.B (radius j) ∧ 1 ≤ S.B (radius j) := by
    have hr := (index_radius hs.one he hj).1
    have h0 : (0:ℝ) < (n:ℝ)^(e/2) := by positivity
    have hm := h.mono (mem_Ioi.mpr h0) (mem_Ioi.mpr (h0.trans_le hr)) hr
    exact ⟨hs.slack.1.trans hm,hs.slack.2.trans hm⟩
  have hsite (z : ℤ) (hz : |(z:ℝ)| ≤ 2*n) : |((z-q.2:ℤ):ℝ)| ≤ (n:ℝ)^(4:ℝ) := by
    push_cast
    exact (abs_sub _ _).trans ((add_le_add hz h3).trans (by linarith [hs.box]))
  refine ⟨?_,h2,?_,?_,fun j hj => ?_,fun j hj => ⟨(hB j hj).1,by linarith [(hB j hj).2]⟩,
    fun j hj => ?_⟩
  · have : (0:ℝ) ≤ q.1 := le_trans (by positivity) h1
    exact_mod_cast this
  · have : 0 ≤ (Cs+1)*(n:ℝ)^(1+ζ) := (abs_nonneg _).trans h3
    have h4 : 0 ≤ (n:ℝ)^(1+ζ) := by positivity
    refine le_trans ?_ hs.card
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))
  · rintro (_ | _) k
    · exact hsite _ (hl k)
    · exact hsite _ hj
  · exact (mul_le_mul_of_nonneg_left (index_radius hs.one he hj).2 (by norm_num)).trans
      (hs.room.trans h1)
  · obtain ⟨h4,h5⟩ := hB j hj
    change _ ≤ S.B (radius j)^2 ∧ 1 ≤ S.B (radius j)^2
    constructor <;> nlinarith

/-- The moment of a weighted sum over the scales. -/
lemma good_sum {μ : Measure AxisZ} {I : Finset ℕ} {w : ℕ → ℕ} {f : ℕ → AxisZ → ℝ≥0∞}
    (hf : ∀ j ∈ I, Measurable (f j)) {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {K : ℝ≥0∞} (hI : (I.card:ℝ) ≤ a) (hw : ∀ j ∈ I, (w j:ℝ) ≤ b)
    (hm : ∀ j ∈ I, ∫⁻ X, f j X^k ∂μ ≤ K) :
    ∫⁻ X, (∑ j ∈ I, (w j:ℝ≥0∞)*f j X)^k ∂μ ≤ ENNReal.ofReal (a^(k+1)*b^k)*K := by
  have hI' : (I.card:ℝ≥0∞) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hI
  have hw' (j : ℕ) (hj : j ∈ I) : (w j:ℝ≥0∞) ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hw j hj)
  have hmeas (j : ℕ) (hj : j ∈ I) : Measurable fun X => ((w j:ℝ≥0∞)*f j X)^k :=
    ((hf j hj).const_mul _).pow_const k
  calc _ ≤ ∫⁻ X, (I.card:ℝ≥0∞)^k*∑ j ∈ I, ((w j:ℝ≥0∞)*f j X)^k ∂μ :=
        lintegral_mono fun X => power_sum I _ hk
    _ = (I.card:ℝ≥0∞)^k*∑ j ∈ I, (w j:ℝ≥0∞)^k*∫⁻ X, f j X^k ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hmeas),
          lintegral_finsetSum _ hmeas]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [mul_pow]
        exact lintegral_const_mul _ ((hf j hj).pow_const k)
    _ ≤ (I.card:ℝ≥0∞)^k*∑ _j ∈ I, ENNReal.ofReal b^k*K := by
        refine mul_le_mul_right (Finset.sum_le_sum fun j hj => ?_) _
        exact mul_le_mul' (pow_le_pow_left (hw' j hj) k) (hm j hj)
    _ = (I.card:ℝ≥0∞)^(k+1)*(ENNReal.ofReal b^k*K) := by
        rw [Finset.sum_const,nsmul_eq_mul,pow_succ,mul_assoc]
    _ ≤ ENNReal.ofReal a^(k+1)*(ENNReal.ofReal b^k*K) :=
        mul_le_mul_left (pow_le_pow_left hI' _) _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ha,ENNReal.ofReal_pow hb,mul_assoc]

/-- A union over the box of preimages of rare events. -/
lemma union_rare {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} {μ : Measure AxisZ}
    {X : Ω → AxisZ} (hX : MeasurePreserving X R μ) (O : Finset (ℤ × ℤ)) (F : ℤ × ℤ → Set AxisZ)
    {m A J : ℝ} {n : ℕ} (hn : (0:ℝ) < n) (hO : (O.card:ℝ) ≤ (n:ℝ)^m)
    (hF : ∀ q ∈ O, μ (F q) ≤ ENNReal.ofReal (A*(n:ℝ)^(-(J+m)))) :
    R (⋃ q ∈ O, X ⁻¹' F q) ≤ ENNReal.ofReal (A*(n:ℝ)^(-J)) := by
  calc _ ≤ ∑ q ∈ O, R (X ⁻¹' F q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ O, ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := Finset.sum_le_sum fun q hq =>
        (hX.measure_preimage_le _).trans (hF q hq)
    _ = (O.card:ℝ≥0∞)*ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((n:ℝ)^m)*ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hO
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_left_comm,← Real.rpow_add hn]
        congr 2; ring

end TetrominoDeposition.Exchange.Moments
