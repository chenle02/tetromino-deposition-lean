/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. From stationary bond differences to the
pinned profile. Book, Chapter 20. Adapted from Sh/Scales/PairSegment.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairVariation

public import TetrominoDeposition.Ages.StationaryProfileSum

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
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma coord_bound {K : ℝ} (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (E : Regular g L A f cap) (hT : 1 ≤ T) (hK : 0 < K) (he : err P N ν T ≤ K*f T) (n : ℤ) :
    ∫ p, |p n| ∂ν ≤ (K+2)*(A T+|(n:ℝ)| * f T) := by
  have := V.attains.1
  let m := Upright.Growth.mean P N T 0
  let F (i : ℤ) := fun z : Profile ℝ × Ω => |flatAt N T i z.2 - m|
  have fi (i) : Integrable (F i) (ν.prod P) :=
    (((data I V H T i).1.sub (integrable_const m)).abs).comp_snd ν
  have fe (i) : (∫ z, F i z ∂ν.prod P) = L T := by
    unfold F
    rw [integral_fun_snd (fun ω => |flatAt N T i ω - m|),probReal_univ,one_smul]
    exact ((flat_id I.1 H T i).comp (continuous_abs.measurable.comp
      (measurable_id.sub_const m))).integral_eq.trans ((V.laws Ω P N H).2 T)
  have ui (i) := (data I V H T i).2.2.2.2.1
  have hseg := profile_segment (f := U N T) ui (H := K*f T)
    (fun i => (delta_law I.1 V H T i).integral_eq.trans_le he) n
  have hy := (V.attains.2.2.2.2.2 Ω P N H T).integral_comp
    (V.attains.2.2.2.1 n).abs.aestronglyMeasurable
  change (∫ z, |Y N T n z - Y N T 0 z| ∂ν.prod P) = _ at hy
  rw [← hy]
  have yi (i) := (data I V H T i).2.2.1
  have hi : Integrable (fun z => |U N T n z - U N T 0 z|) (ν.prod P) :=
    ((ui n).sub (ui 0)).abs
  have hj : Integrable (fun z => |U N T n z - U N T 0 z| + F n z) (ν.prod P) := hi.add (fi n)
  have hb := integral_mono ((yi n).sub (yi 0)).abs (hj.add (fi 0)) (fun z => by
    simp only [Pi.add_apply,Pi.sub_apply,F]
    rw [show Y N T n z - Y N T 0 z =
      U N T n z - U N T 0 z + (flatAt N T n z.2 - m) - (flatAt N T 0 z.2 - m) by
        unfold U; ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _))
  simp only [Pi.add_apply] at hb
  rw [integral_add hj (fi 0),integral_add hi (fi n),fe,fe] at hb
  have ht : (0:ℝ) < T := by exact_mod_cast zero_lt_one.trans_le hT
  have hm := (E.2.1 T hT).2.2.1.1 (mem_image_of_mem _ (show T ∈ Icc 1 T from ⟨hT,le_rfl⟩))
  simp only [div_self ht.ne',Real.one_rpow,mul_one] at hm
  have ha := zero_lt_one.trans_le (E.2.1 T hT).1
  have hf := (E.2.1 T hT).2.1
  exact hb.trans (by linarith only [hm,hseg,mul_pos hK ha,mul_nonneg (abs_nonneg (n:ℝ)) hf.le])

end TetrominoDeposition.Sh.UprightScales.Compare
