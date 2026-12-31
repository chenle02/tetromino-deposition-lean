/-
Le Chen. Flat steering between prescribed sites on a shorter horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.SteerPass
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma shorter_steer (G : X.GapSetup ν cap) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 1 ≤ r → ∃ τ ∈ Icc 0 (A*r),
      ∀ x y : ℤ, |(x:ℝ)-y| ≤ X.width 0 (1/8) cap r →
        3/4 ≤ X.law.real (X.success 0 τ 0 (G.K*G.K*X.envelope 0 (1/8) r) x y) := by
  let A := max 1 (G.K*(1+G.K*G.K))
  refine ⟨A,le_max_left _ _,?_⟩
  intro r hr
  obtain ⟨l,D,_,_,_,_,hD,hw,_,τ,hτ,a,ha,hs⟩ :=
    flat_terminal G.scores G.ha G.horizons hr
  refine ⟨τ,⟨hτ.1,?_⟩,?_⟩
  · have hr' := zero_le_one.trans hr
    have hb := ((G.horizons 0 G.zero_band).1 r hr).2.1
    have he := hb.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_self_iff.mpr (Or.inr hr)) G.hK.le)
    have hd := hD.trans (mul_le_mul_of_nonneg_left he G.hK.le)
    refine (hτ.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) G.hK.le)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_max_right 1 (G.K*(1+G.K*G.K))) hr')
  intro x y hxy
  have hs' := hs (x-y) (by rw [ha rfl,Int.cast_zero,sub_zero,Int.cast_sub]; exact hxy.trans hw)
  have hlaw := slab_test_law G.kernel le_rfl hτ.1 0 (x-y) y (fun q => τ*X.speed 0-G.K*D ≤ q)
  rw [sub_add_cancel] at hlaw
  refine (hs'.trans_eq hlaw.symm).trans (measureReal_mono ?_)
  rintro ω ⟨q,hq,hq'⟩
  refine ⟨q,hq,le_trans (sub_le_sub_left ?_ _) hq'⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hD G.hK.le

end TetrominoDeposition.Ages.Diagram.GapSetup
