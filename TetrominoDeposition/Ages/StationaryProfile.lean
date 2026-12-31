/-
Le Chen. The stationary pinned height from the mean discrepancy on a bond. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryProfileSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {t : ℝ}

lemma profile_pin_le (X : Diagram Ω) (t : ℝ) (m : ℤ) (z : Profile ℝ × Ω) :
    |repin (X.evolve t z.1 z.2) m| ≤ |X.profileDelta t m z - X.profileDelta t 0 z| +
      (|X.score 0 t 0 m z.2 - X.mean t 0| + |X.score 0 t 0 0 z.2 - X.mean t 0|) := by
  have he : repin (X.evolve t z.1 z.2) m =
      X.profileDelta t m z - X.profileDelta t 0 z +
        ((X.score 0 t 0 m z.2 - X.mean t 0) - (X.score 0 t 0 0 z.2 - X.mean t 0)) := by
    unfold profileDelta repin
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))

lemma stationary_profile (h : LineInput.{v}) (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (ht : 0 ≤ t) {B H : ℝ} (hf : X.fluct t 0 ≤ B)
    (he : (∫ z, |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|
      ∂ν.prod X.law) ≤ H) (m : ℤ) :
    (∫ P, |P m| ∂ν) ≤ 2*B + |(m:ℝ)| * H := by
  let _ := hl.1
  let F (i : ℤ) (z : Profile ℝ × Ω) := |X.score 0 t 0 i z.2 - X.mean t 0|
  have hi (i : ℤ) : Integrable (F i) (ν.prod X.law) :=
    ((X.score_integrable h 0 t 0 i).sub (integrable_const _)).abs.comp_snd ν
  have hb (i : ℤ) : (∫ z, F i z ∂ν.prod X.law) ≤ B := by
    have hm : Measurable (fun x : ℝ => |x-X.mean t 0|) :=
      continuous_abs.measurable.comp (measurable_id.sub measurable_const)
    unfold F
    rw [integral_fun_snd (fun ω => |X.score 0 t 0 i ω - X.mean t 0|),probReal_univ,one_smul]
    exact ((X.score_law h 0 t 0 i).comp hm).integral_eq.trans_le hf
  have hp := (hv.2 t ht).1
  have hm : Integrable (fun P => |P m|) ν := (hv.1 m).1.abs
  have hd := profileDelta_integrable h hl hv ht
  have hd' : Integrable (fun z => |X.profileDelta t m z - X.profileDelta t 0 z|)
      (ν.prod X.law) := ((hd m).sub (hd 0)).abs
  have hs : Integrable (fun z => F m z + F 0 z) (ν.prod X.law) := (hi m).add (hi 0)
  rw [← hp.integral_comp hm.aestronglyMeasurable]
  refine (integral_mono (hp.integrable_comp hm) (hd'.add hs) (X.profile_pin_le t m)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hd' hs,integral_add (hi m) (hi 0)]
  linarith only [stationary_profile_sum h hl hv ht he m,hb m,hb 0]

end TetrominoDeposition.Ages.Diagram
