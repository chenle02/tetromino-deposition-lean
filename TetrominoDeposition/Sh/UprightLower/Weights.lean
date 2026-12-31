/- Le Chen. I6, Chapter 20. The order-zero replay weight counts exactly the contact at price
a/4. Compare Sh/Contacts/{Sections,Accumulate}. -/
module

public import TetrominoDeposition.Sh.UprightLower.Offers
public import TetrominoDeposition.Sh.UprightContacts.Core.Cumulative
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical IntegerContacts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- At order zero the earlier integral drops out even when it is infinite.
In particular the sum here still ranges over every original quarter price. -/
lemma weight_zero (m : Counts) (t : Time) (n : ℕ) (a : ℤ) (h s : ℝ) :
    weight m t [(0,0)] [(n,price a)] 0 h 0 s.toNNReal =
      {y : ℝ | Contacts.Contact m t y.toNNReal [(0,0)] [(n,0)] a h}.indicator
        (fun _ => (1 : ℝ≥0∞)) s := by
  have he := offer_contact m t s.toNNReal n a h
  by_cases hc : Contacts.Contact m t s.toNNReal [(0,0)] [(n,0)] a h
  · simp only [IntegerContacts.weight, pow_zero, Set.indicator, mem_ofPred_eq,
      ite_eq_left hc, ite_eq_left (he.mpr hc)]
  · simp only [IntegerContacts.weight, pow_zero, Set.indicator, mem_ofPred_eq,
      ite_eq_right hc, ite_eq_right (mt he.mp hc)]

def contactMean (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, Contacts.time (N ω) t [(0,0)] [(n,0)] h ^ 1 ∂P

lemma mean_weight_ae (hc : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) (h : ℝ) :
    AEMeasurable (fun r : ℝ => ∫⁻ ω, weight (N ω) t [(0,0)] [(n,price a)] 0 h 0 r.toNNReal ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
  (weight_joint_ae pathMaxima scoreMaxima hc t [(0,0)] [(n,price a)] 0 h 0).lintegral_prod_left'

lemma weight_sum (hc : Clocks P N) (t : Time) (n : ℕ) (h : ℝ) :
    (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω,
      weight (N ω) t [(0,0)] [(n,price a)] 0 h 0 r.toNNReal ∂P) = contactMean P N t n h := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let F := fun (a : ℤ) (ω : Ω) (r : ℝ) =>
    weight (N ω) t [(0,0)] [(n,price a)] 0 h 0 r.toNNReal
  have hf (a : ℤ) : AEMeasurable (Function.uncurry (F a)) (P.prod μ) :=
    weight_joint_ae pathMaxima scoreMaxima hc t [(0,0)] [(n,price a)] 0 h 0
  calc
    _ = ∑' a : ℤ, ∫⁻ ω, ∫⁻ r, F a ω r ∂μ ∂P :=
      tsum_congr fun a => (lintegral_lintegral_swap (hf a)).symm
    _ = ∫⁻ ω, ∑' a : ℤ, ∫⁻ r, F a ω r ∂μ ∂P :=
      (lintegral_tsum fun a => (hf a).lintegral_prod_right).symm
    _ = _ := by simp only [F,weight_zero,contactMean,Contacts.time,pow_one,μ]

lemma accumulate (hc : Clocks P N) (t : Time) (n : ℕ) (q : ℕ → ℝ≥0∞) (h : ℕ → ℝ) :
    (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∑' j : ℕ,
      q j * ∫⁻ ω, weight (N ω) t [(0,0)] [(n,price a)] 0 (h j) 0 r.toNNReal ∂P) =
      ∑' j, q j * contactMean P N t n (h j) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let f := fun (a : ℤ) (j : ℕ) (r : ℝ) =>
    ∫⁻ ω, weight (N ω) t [(0,0)] [(n,price a)] 0 (h j) 0 r.toNNReal ∂P
  have hm (a : ℤ) (j : ℕ) : AEMeasurable (f a j) μ :=
    mean_weight_ae hc t n a (h j)
  have inner (a : ℤ) : (∫⁻ r, ∑' j, q j * f a j r ∂μ) =
      ∑' j, q j * ∫⁻ r, f a j r ∂μ := by
    rw [lintegral_tsum fun j => (hm a j).const_mul (q j)]
    exact tsum_congr fun j => lintegral_const_mul'' _ (hm a j)
  change (∑' a, ∫⁻ r, ∑' j, q j * f a j r ∂μ) = _
  rw [tsum_congr inner, tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (q j * ·) (weight_sum hc t n (h j))

end TetrominoDeposition.Sh.Upright.Ties
