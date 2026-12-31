/-
Le Chen. Moment bounds for any version of the short interval maximum. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.PeakTail
public import TetrominoDeposition.Speed.RaysCost.Variation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

lemma window_exp (hb : Bounds X u ν h T C c) (hh : 0 < h) (hd : 0 < D X u T) (hc : 0 < c)
    {ρ : ℝ} (hr : 4 * ρ ≤ 1) (hR : 1 ≤ ρ * D X u T) (w : ℝ) {f : Ω → ℝ}
    (hf : IdentDistrib f
      (peak X u T 0 (window w (ρ * D X u T)) (window_ne w hR)) X.law X.law) :
    Integrable (fun ω => Real.exp (c/4 * |f ω|)) X.law ∧
      (∫ ω, Real.exp (c/4 * |f ω|) ∂X.law) ≤ Diagram.choiceExpConstant c (C+C) 0 := by
  let R := ρ * D X u T
  have hlen : 4 * R ≤ D X u T := by
    unfold R
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hd.le hr
  have hw (y : ℤ) (hy : y ∈ window w R) :
      (⌊w-R⌋ : ℤ) ≤ (y:ℝ) ∧ (y:ℝ) ≤ (⌊w-R⌋ : ℤ) + D X u T := by
    obtain ⟨ha,hb'⟩ := Finset.mem_Icc.mp hy
    refine ⟨Int.cast_le.mpr ha,(Int.cast_le.mpr hb').trans ?_⟩
    exact sub_le_iff_le_add'.mp ((window_size w hR).trans hlen)
  have ht (z : ℝ) (hz : 1 ≤ z) : X.law.real {ω | z < |f ω|} ≤ (C+C) * Real.exp (-c*z) := by
    have hm : MeasurableSet {s : ℝ | z < |s|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    exact (congrArg ENNReal.toReal (hf.measure_mem_eq hm)).trans_le
      (peak_tail hb hh hd (window_ne w hR) hw z hz)
  simpa only [pow_zero,one_mul] using Diagram.choice_exp_moment
    (f := fun ω => |f ω|) (continuous_abs.measurable.comp_aemeasurable hf.aemeasurable_fst)
    (Eventually.of_forall fun _ => abs_nonneg _) hc
    (by linarith only [hc] : 0 ≤ c/4) le_rfl ht 0

lemma window_law (X : Diagram Ω) (u T a : ℝ) (F : Finset ℤ) (hF : F.Nonempty)
    {g : Ω → ℤ → ℝ} (hg : Measurable g)
    (he : ∀ᵐ ω ∂X.law, ∀ y, g ω y = X.score a T u y ω) :
    IdentDistrib (readMax X u T F hF ∘ g) (peak X u T 0 F hF) X.law X.law := by
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq
    ((read_meas X u T F hF).comp hg).aemeasurable ?_) (peak_law X u T a F hF)
  filter_upwards [he] with ω hω
  exact congrArg (readMax X u T F hF) (funext hω)

end TetrominoDeposition.Speed.RaysCost
