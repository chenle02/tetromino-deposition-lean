/-
Le Chen. `UniformLateRecursion` from the estimate at one contact, by
integration over the cut and summation over the prices. Book, Chapter 19, L:mix-pair.
-/
module

public import TetrominoDeposition.Mix.LateGood

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

/-- The failed tests: the sum over the radii of the near winners counted at contacts. -/
lemma loss_cost (hT : 0 ≤ T) (hm : 1 ≤ m) (p : ℕ) (om h A D c : ℝ) :
    ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c =
      ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
        ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) * touchCount X T m p (D * 2^l)
          else 0) := by
  let e : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om))))
  have hf : ∀ (a : ℤ) (l : ℕ), AEMeasurable (countCut X T m a (D * 2^l))
      (volume.restrict (Ioc 0 T)) := fun a l => cut_meas X hT hm a _
  have inner : ∀ a : ℤ, ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c =
      ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then e l * ∫⁻ r in Ioc 0 T,
        countCut X T m a (D * 2^l) r else 0) := by
    intro a
    unfold lateLoss
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun l => ?_]
    · congr 1
      refine tsum_congr fun l => ?_
      split
      · exact lintegral_const_mul'' _ (hf a l)
      · exact lintegral_zero
    · split
      · exact (hf a l).const_mul _
      · exact aemeasurable_const
  calc _ = ∑' a : ℤ, ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then e l * (priceWeight X p a *
          ∫⁻ r in Ioc 0 T, countCut X T m a (D * 2^l) r) else 0) := by
        refine tsum_congr fun a => ?_
        rw [inner, mul_left_comm, ← ENNReal.tsum_mul_left (a := priceWeight X p a)]
        congr 1
        refine tsum_congr fun l => ?_
        split
        · exact mul_left_comm _ _ _
        · exact mul_zero _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        congr 1
        refine tsum_congr fun l => ?_
        split
        · rw [ENNReal.tsum_mul_left]
          rfl
        · exact tsum_zero

/-- **L:mix-pair far from the final age.** -/
theorem late_recursion (hL : LevelTests.{v}) (ht : UniformSlabTests.{v})
    (hg : UniformGoodChange.{v}) (hQ : CalmFamily.{v}) : UniformLateRecursion.{v} := by
  obtain ⟨η,hη,hη1,cut⟩ := late_cut hL ht hg hQ
  refine ⟨η,hη,hη1,fun om h0 hom => ?_⟩
  obtain ⟨P₁,A,B,D,c,H,hA,hB,hD,hc,hH,cut⟩ := cut om h0 (by linarith)
  refine ⟨max 1 P₁,le_max_left _ _,fun P hP p => ⟨A,B,D,c,H,hA,hB,hD,hc,hH,
    fun S _ X T hT m hm h hh => ?_⟩⟩
  have h1 : 1 ≤ h := hH.trans hh
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hP0 : (0:ℝ) < h ^ P := Real.rpow_pos_of_pos (by linarith) _
  set K := ENNReal.ofReal (A * Real.exp (A * h ^ (1-η)))
  have one : ∀ a : ℤ, ∫⁻ r in Ioc (3*h^P) T, countCut X T m a h r ≤
      K * (∫⁻ r in Ioc 0 T, X.law (touches X T r m a (B*h))) +
        ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c := by
    intro a
    calc _ ≤ ∫⁻ r in Ioc (3*h^P) T, (K * X.law (touches X T r m a (B*h)) +
            lateLoss X T r m a om h A D c) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have hr0 : 0 ≤ r := by linarith [hr.1]
          lift r to ℝ≥0 using hr0
          lift T to ℝ≥0 using hT0
          refine cut S X T r (NNReal.coe_le_coe.1 hr.2) m hm a h hh ?_
          rw [← Real.rpow_natCast]
          have := Real.rpow_le_rpow_of_exponent_le h1 ((le_max_right (1:ℝ) P₁).trans hP)
          linarith [hr.1]
      _ ≤ ∫⁻ r in Ioc 0 T, (K * X.law (touches X T r m a (B*h)) +
            lateLoss X T r m a om h A D c) :=
          lintegral_mono_set (Ioc_subset_Ioc_left (by linarith))
      _ = _ := by
          rw [lintegral_add_left' ((touch_meas X hT0 hm a _).const_mul _),
            lintegral_const_mul'' _ (touch_meas X hT0 hm a _)]
  calc lateCount X T m p h P ≤ ∑' a : ℤ, priceWeight X p a *
        (K * (∫⁻ r in Ioc 0 T, X.law (touches X T r m a (B*h))) +
          ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c) :=
        tsum_le_tsum fun a => mul_le_mul_right (one a) _
    _ = K * touchTime X T m p (B*h) + ∑' a : ℤ, priceWeight X p a *
          ∫⁻ r in Ioc 0 T, lateLoss X T r m a om h A D c := by
        unfold touchTime
        rw [← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun a => ?_
        rw [mul_add, mul_left_comm]
    _ = _ := by rw [loss_cost X hT0 hm p om h A D c]

end TetrominoDeposition.Mix
