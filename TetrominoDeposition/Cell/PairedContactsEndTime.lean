/-
Le Chen. Integrating the price estimate up to the time cutoff. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndMoments

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedEnd

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {m : Counts} {s t : Time} {y a i : ℤ} {h : ℝ}

lemma at_time (hc : MarkedClocks α μ N M) (hst : s ≤ t) (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) (hh : 1 ≤ h) :
    ∑' a, weight p a * countAt μ N M t n a h s ≤
      ENNReal.ofReal (3*h * (1+h)^p) * (ENNReal.ofReal (scale μ N M t n p) *
        ((1 + FixedCount.moment μ N M t s 0 (p+2) h) +
          (1 + FixedCount.moment μ N M t s n (p+2) h))) := by
  obtain ⟨Z, hZ, hz, hz'⟩ := normalize hc t n p
  let K := fun (i : ℤ) (w : Ω) =>
    (FixedCount.count (N w) (marks (M w)) t s i h : ℝ≥0∞)
  have hm (i : ℤ) : AEMeasurable (fun w => (K i w)^(p+2)) μ :=
    ((MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp_aemeasurable
      (FixedCount.count_aemeasurable hc hst i h)).pow_const _
  refine (countAt_price hc hst n hn p hh).trans ?_
  refine le_trans (b := ∫⁻ w, ENNReal.ofReal (3*h * (1+h)^p) *
    (ENNReal.ofReal (scale μ N M t n p) *
      ((Z w + (K 0 w)^(p+2)) + (Z w + (K n w)^(p+2)))) ∂μ) ?_ ?_
  · refine lintegral_mono fun w => mul_le_mul_right ?_ _
    rw [mul_add, mul_add]
    exact add_le_add (hz' w _) (hz' w _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (f := fun w => Z w + (K 0 w)^(p+2)) (hZ.add (hm 0)), lintegral_add_left' hZ,
      lintegral_add_left' hZ, hz]
    exact le_rfl

/-- Sum before integration using measurability in the launch time. -/
lemma end_le (hc : MarkedClocks α μ N M) (t : Time) (n : ℕ) (hn : 1 ≤ n) (p : ℕ)
    (hh : 1 ≤ h) (P : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ s : Time, s ≤ t → (s:ℝ) ≤ 3*h^P → ∀ i : ℤ,
      FixedCount.moment μ N M t s i (p+2) h ≤ ENNReal.ofReal L) :
    endContactCount μ N M t n p h P ≤
      ENNReal.ofReal ((3*h * (1+h)^p) * (scale μ N M t n p * ((1+L)+(1+L))) *
        (3*h^P)) := by
  let I := Ioc (0:ℝ) (min (t:ℝ) (3*h^P))
  have hy : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have hs : I ⊆ Ioc (0:ℝ) (t:ℝ) := Ioc_subset_Ioc_right (min_le_left _ _)
  have hmeas (a : ℤ) :
      AEMeasurable (fun s : ℝ => countAt μ N M t n a h s.toNNReal)
        (volume.restrict I) :=
    (count_meas hc t n hy a h).mono_measure (Measure.restrict_mono hs le_rfl)
  let B := 3*h * (1+h)^p
  let T := scale μ N M t n p
  let A := ENNReal.ofReal B * (ENNReal.ofReal T *
    ((1 + ENNReal.ofReal L) + (1 + ENNReal.ofReal L)))
  refine le_trans (b := ∫⁻ _s in I, A) ?_ ?_
  · unfold endContactCount
    have eq (a : ℤ) : weight p a * (∫⁻ s in I, countAt μ N M t n a h s.toNNReal) =
        ∫⁻ s in I, weight p a * countAt μ N M t n a h s.toNNReal :=
      (lintegral_const_mul'' _ (hmeas a)).symm
    unfold I at eq
    simp_rw [eq]
    rw [← lintegral_tsum (fun a => (hmeas a).const_mul (weight p a))]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have ht : x.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr (hs hx).2
    have hu : (x.toNNReal:ℝ) ≤ 3*h^P := by
      rw [Real.coe_toNNReal _ hx.1.le]
      exact hx.2.trans (min_le_right _ _)
    exact (at_time hc ht n hn p hh).trans (mul_le_mul_right (mul_le_mul_right
      (add_le_add (add_le_add le_rfl (hm _ ht hu 0)) (add_le_add le_rfl (hm _ ht hu n))) _) _)
  · rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    have hB : 0 ≤ B := by unfold B; positivity
    have hT : 0 ≤ T := scale_nonneg _ _ _ _ _ _
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans_eq ?_
    change A * _ = ENNReal.ofReal (B * (T * ((1+L)+(1+L))) * _)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B * (T * ((1+L)+(1+L)))),
      ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hT,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one]

end PairedEnd

end TetrominoDeposition.Cell
