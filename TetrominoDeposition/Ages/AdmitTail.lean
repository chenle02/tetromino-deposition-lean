/-
Le Chen. Path tails at the admissible cutoff. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AdmitGain
public import TetrominoDeposition.Ages.TailChange
public import TetrominoDeposition.Ages.WideRise
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u l r D M a c C η A c' C' : ℝ} {N : ℕ}

lemma LocalMoments.test (hm : X.LocalMoments M u r D (D/l))
    (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hr : 0 ≤ r) (hl : l ∈ Ioc 0 1) (hD : 0 < D)
    (hd : r*X.curvature u l ≤ D) (hN : 3 ≤ N)
    (hM : M ≤ N) (hη : 4 ≤ (N:ℝ)*η) :
    X.TestAt η u r l (N*D) := by
  have hn : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN' : 0 < (N:ℝ) := by linarith only [hn]
  have h' : 2*(N:ℝ)+1 ≤ (N:ℝ)^2 := by nlinarith only [hn]
  obtain ⟨hi,hb⟩ := wide_rise_sq (N := N) h (div_pos hD hl.1) (by omega)
    hm.2.2.2.1 hm.2.2.2.2
  refine ⟨fun p hp => (hm.1 p hp).trans (mul_le_mul_of_nonneg_right hM hD.le),
    ?_,?_,admit_gain hk hs hu hm hr hl hd (mul_pos hN' hD) ?_⟩
  · rwa [mul_div_assoc]
  · rw [mul_div_assoc,mul_pow]
    exact hb.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hη hD.le]

lemma admissible_tails (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (hp : X.PathTest a η A c' C') (hu : |u| ≤ a)
    (hm : X.LocalMoments M u r D (D/l)) (hr : 1 ≤ r) (hl : l ∈ Ioc 0 1)
    (hD : 1 ≤ D) (hd : r*X.curvature u l ≤ D) (hN : 3 ≤ N)
    (hM : M ≤ N) (hη : 4 ≤ (N:ℝ)*η) (hc : 0 < c') (hC : 0 < C') :
    ∃ ξ : ℝ, (u = 0 → ξ = 0) ∧ X.Tails (c'/N) (C'+Real.exp c') u r l D ξ := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD' := zero_lt_one.trans_le hD
  have ht := hm.test h hk hs hu (zero_le_one.trans hr) hl hD' hd hN hM hη
  obtain ⟨ξ,hz,hξ⟩ := (hp u hu r hr l hl _ (one_le_mul_of_one_le_of_one_le hn hD) ht).2
  exact ⟨ξ,hz,hξ.allowance hc hC hn hD' hl.1⟩

end Diagram

end TetrominoDeposition.Ages
