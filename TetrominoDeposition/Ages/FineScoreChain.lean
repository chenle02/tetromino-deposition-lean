/-
Le Chen. Joining short pieces and absorbing the number of terminal boxes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullChain
public import TetrominoDeposition.Ages.SpreadFull
public import TetrominoDeposition.Ages.AdmitMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C θ cap u T P r l ξ b B D z : ℝ} {m n : ℕ}

lemma fine_score_deficit (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hr : r ∈ Icc 1 T)
    (ha : X.Admissible u θ cap T P) :
    r*X.speed u - X.mean r u ≤ X.budget u θ T P r := by
  obtain ⟨hi,hb,_⟩ := admissible_at ha hr
  have hj := ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r
    (zero_le_one.trans hr.1)).1
  have he : (∫ ω, r*X.speed u - X.score 0 r u 0 ω ∂X.law) ≤
      ∫ ω, X.shortfall u r ω ∂X.law :=
    integral_mono ((integrable_const _).sub hj) hi (fun _ => le_max_left _ _)
  rw [integral_sub (integrable_const _) hj,integral_const,probReal_univ,one_smul] at he
  exact he.trans hb

/-- After subtracting the deficit, the piece threshold is at least 4*z.
This leaves an exponential factor for the union over terminal boxes. -/
lemma fine_score_chain (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.FullTail u (r/n) l ξ B (X.speed u)) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hD : 0 < D)
    (hd : r*X.speed u - X.mean r u ≤ D) (hb : 8*B ≤ b*D)
    (hz : 1 ≤ z) (hz' : 2 ≤ z*b) (he : (m:ℝ)*chainCost^n ≤ z)
    (F : Finset ℤ) (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ m*(B/l)) :
    X.law.real {ω | ∃ y ∈ F, z*(b*D) < X.score 0 r u y ω - X.mean r u} ≤
      Real.exp (-z) := by
  let E (y : ℤ) := {ω | z*(b*D) < X.score 0 r u y ω - X.mean r u}
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hw : |u-u| ≤ l/4 := by rw [sub_self,abs_zero]; exact div_nonneg hl.le (by norm_num)
  have hG (G : Finset ℤ) (hg : ∀ i ∈ G, ∀ j ∈ G, (i:ℝ)-j ≤ B/l) :
      X.law.real {ω | ∃ y ∈ G, ω ∈ E y} ≤ chainCost^n * Real.exp (-(4*z)/2) := by
    have h' := full_chain h hk ht (div_nonneg hr hn'.le) hl hB hw n (4*z) G hg
    rw [sub_self,zero_mul,add_zero,mul_div_cancel₀ _ hn'.ne'] at h'
    refine (measureReal_mono ?_).trans h'
    rintro ω ⟨y,hy,hy'⟩
    change z*(b*D) < X.score 0 r u y ω - X.mean r u at hy'
    refine ⟨y,hy,?_⟩
    linarith only [hy',hd,mul_le_mul_of_nonneg_left hb (zero_le_one.trans hz),
      mul_le_mul_of_nonneg_right hz' hD.le]
  refine (spread (div_pos hB hl) hm E hG F hF).trans ?_
  have hc := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show z + -(4*z)/2 = -z by ring]

end TetrominoDeposition.Ages.Diagram
