/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Integrating an integer tail through a finite
cutoff. Book, Chapter 20. Adapted from Sh/Scales/PairCutoff.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairScales

public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

lemma tail_one {F : Ω → ℝ} (hi : AEMeasurable F P) (hn : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (hc : 0 < c) (hB : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*B < F ω} ≤ C * Real.exp (-(c*z))) :
    Integrable F P ∧ (∫ ω, F ω ∂P) ≤ |tailFactor c C 1| * B := by
  have h := tail_power (C := C) hi hn hc hB (fun z hz => by rw [neg_mul c]; exact ht z hz) 1
  simp only [pow_one] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB.le)⟩

lemma truncated {F G : Ω → ℝ} {m : ℕ} (hi : Integrable F P) (hg : Integrable G P)
    (hn : ∀ᵐ ω ∂P, 0 ≤ G ω) (ha : 0 ≤ a) (hm : 1 ≤ m) (hC : 0 < C)
    (hc : 0 < c) (hB : 0 < B) (he : ∀ᵐ ω ∂P, F ω ≤ G ω + a)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.real {ω | j*B < F ω} ≤ C * Real.exp (-(c*j))) :
    (∫ ω, F ω ∂P) ≤ |tailFactor c C 1| * (2*B) + (∫ ω, G ω ∂P) +
      C * Real.exp (-(c*m)) * a := by
  let g := fun ω => min (max (F ω) 0) (m*B)
  have hi' : AEMeasurable g P := (hi.aemeasurable.max aemeasurable_const).min aemeasurable_const
  have hn' (ω) : 0 ≤ g ω := le_min (le_max_right _ _) (by positivity)
  have ht' (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z * (2*B) < g ω} ≤ C * Real.exp (-(c*z)) := by
    have hz' := zero_lt_one.trans_le hz
    have hj : (⌈z⌉₊:ℝ) ≤ z*2 := by linarith only [Nat.ceil_lt_add_one hz'.le,hz]
    have hh (ω) (hω : z*(2*B) < g ω) : (⌈z⌉₊:ℝ)*B < F ω ∧ (⌈z⌉₊:ℝ) < m := by
      have h := (mul_le_mul_of_nonneg_right hj hB.le).trans_lt (by rwa [mul_assoc] : z*2*B < g ω)
      exact ⟨(lt_max_iff.mp (h.trans_le (min_le_left _ _))).resolve_right
        (not_lt.mpr (by positivity)),lt_of_mul_lt_mul_right (h.trans_le (min_le_right _ _)) hB.le⟩
    by_cases hm' : ⌈z⌉₊ ≤ m
    · refine le_trans (mono_ae (U := {ω | ⌈z⌉₊*B < F ω}) (Eventually.of_forall fun ω h => (hh ω h).1)) ?_
      exact (ht _ (Nat.ceil_pos.mpr hz') hm').trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le))) hC.le)
    have he' : {ω | z * (2*B) < g ω} = ∅ := eq_empty_of_forall_notMem fun ω hω =>
      hm' (le_of_lt (Nat.cast_lt.mp (hh ω hω).2))
    rw [he',measureReal_empty]
    positivity
  obtain ⟨ig,hg'⟩ := tail_one hi' (Eventually.of_forall hn') hc (by positivity) ht'
  let S := {ω | m*B < F ω}
  have hs : NullMeasurableSet S P := hi.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hs' : Integrable (S.indicator (fun _ => a)) P :=
    (integrable_indicator_iff₀ hs).mpr (integrable_const _)
  have ij : Integrable (fun ω => g ω + G ω) P := ig.add hg
  refine (integral_mono_ae hi (ij.add hs') ?_).trans ?_
  · filter_upwards [hn,he] with ω hω h
    simp only [Pi.add_apply]
    by_cases hx : ω ∈ S
    · rw [indicator_of_mem hx]
      linarith only [hn' ω,h]
    rw [indicator_of_notMem hx,add_zero]
    exact (le_min (le_max_left _ _) (le_of_not_gt hx)).trans (le_add_of_nonneg_right hω)
  simp only [Pi.add_apply]
  rw [integral_add ij hs',integral_add ig hg,integral_indicator₀ hs,
    setIntegral_const,smul_eq_mul]
  exact add_le_add (add_le_add_left hg' _) (mul_le_mul_of_nonneg_right (ht m hm le_rfl) ha)

end TetrominoDeposition.Sh.UprightScales.Compare
