/-
Le Chen. Sum the mean gradient discrepancies on either side of the pin. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryProfileError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

lemma profile_segment {S : Type*} [MeasurableSpace S] {P : Measure S} {f : ℤ → S → ℝ}
    {H : ℝ} (hi : ∀ i, Integrable (f i) P)
    (hb : ∀ i : ℤ, (∫ z, |f (i+1) z - f i z| ∂P) ≤ H) (m : ℤ) :
    (∫ z, |f m z - f 0 z| ∂P) ≤ |(m:ℝ)| * H := by
  have step (i j : ℤ) (h : (∫ z, |f i z - f j z| ∂P) ≤ H) :
      (∫ z, |f i z - f 0 z| ∂P) ≤ H + ∫ z, |f j z - f 0 z| ∂P := by
    have ha : Integrable (fun z => |f i z - f j z|) P := ((hi i).sub (hi j)).abs
    have hd : Integrable (fun z => |f j z - f 0 z|) P := ((hi j).sub (hi 0)).abs
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [← integral_add ha hd]
    exact integral_mono ((hi i).sub (hi 0)).abs (ha.add hd)
      (fun z => abs_sub_le (f i z) (f j z) (f 0 z))
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    refine (step _ _ (hb n)).trans ((add_le_add_right ih _).trans_eq ?_)
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (by positivity)]
    ring
  | pred n ih =>
    have hh := hb (-(n:ℤ)-1)
    rw [sub_add_cancel] at hh
    simp_rw [abs_sub_comm (f (-(n:ℤ)) _)] at hh
    refine (step _ _ hh).trans ((add_le_add_right ih _).trans_eq ?_)
    rw [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n),← neg_add',abs_neg,abs_of_nonneg (by positivity)]
    ring

lemma stationary_profile_sum {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ν : Measure (Profile ℝ)} {t H : ℝ} (h : LineInput.{v}) (hl : X.FlatLimit ν)
    (hv : X.Invariant ν) (ht : 0 ≤ t)
    (he : (∫ z, |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|
      ∂ν.prod X.law) ≤ H) (m : ℤ) :
    (∫ z, |X.profileDelta t m z - X.profileDelta t 0 z| ∂ν.prod X.law) ≤ |(m:ℝ)| * H := by
  refine profile_segment (profileDelta_integrable h hl hv ht) (fun i => ?_) m
  simp_rw [profileDelta_step]
  exact ((stationary_gradient_law h hv t i).comp continuous_abs.measurable).integral_eq.trans_le he

end TetrominoDeposition.Ages.Diagram
