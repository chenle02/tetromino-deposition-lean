/-
Le Chen. Integrating the fixed-time estimates. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateRecoverySum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition

universe u

namespace LateBound

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t : Time}

/-- All tests and winners disappear before this integral is taken. -/
lemma integrate (hc : MarkedClocks α μ N M) {y : ℤ} (hy : 1 ≤ y) (p : ℕ)
    {h P η ω A B D c : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hh : 1 ≤ h)
    (hr : ∀ s : Time, 3 * h^P < (s:ℝ) → s ≤ t → ∀ a : ℤ,
      LateSiteRecovery μ N M t s y a h η ω A B D c) :
    lateContactCount μ N M t y p h P ≤
      ENNReal.ofReal (factor A h η) * contactTime μ N M t y p (B*h) +
      ∑' l, kernel A D c ω h l * contactCount μ N M t y p (D * 2^l) := by
  let v := ENNReal.ofReal (factor A h η)
  let g := fun (a : ℤ) (s : ℝ) => μ (contactSet N M t s.toNNReal y a (B*h))
  let e := kernel A D c ω h
  let f := fun (a : ℤ) (s : ℝ) =>
    ∑' l, e l * countAt μ N M t y a (D * 2^l) s.toNNReal
  let I := Ioc (0:ℝ) (t:ℝ)
  let J := Ioc (3*h^P) (t:ℝ)
  have hsub : J ⊆ I := Ioc_subset_Ioc_left (by positivity)
  have hprob : ∀ a, AEMeasurable (g a) (volume.restrict I) :=
    fun a => contact_meas hc t y hy a _
  have per : ∀ a, (∫⁻ s in J, countAt μ N M t y a h s.toNNReal) ≤
      v * (∫⁻ s in I, g a s) + ∫⁻ s in I, f a s := by
    intro a
    rw [← lintegral_const_mul'' _ (hprob a), ← lintegral_add_left' ((hprob a).const_mul v)]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have hst := Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2
    have hcut : 3*h^P < (s.toNNReal:ℝ) := by
      rw [Real.coe_toNNReal _ (hsub hs).1.le]
      exact hs.1
    exact fixed_time hc hst hy ha hb hh (hr _ hcut hst a)
  unfold lateContactCount
  refine (tsum_le_tsum fun a => mul_le_mul_right (per a) (weight p a)).trans ?_
  simp only [mul_add]
  rw [tsum_add]
  refine add_le_add (le_of_eq ?_) (integrate_counts hc t y hy p f e (fun l => D * 2^l)
    (fun _ _ _ => le_rfl))
  unfold contactTime
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => mul_left_comm _ _ _

end LateBound

end TetrominoDeposition.Cell
