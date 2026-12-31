/-
Le Chen. Uniform second moments through the horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ThroughTail
public import TetrominoDeposition.Ages.FlatJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

def FlatThrough (X : Diagram Ω) (K : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ p : ℝ, p ∈ Icc 0 t →
    MemLp (X.score 0 p 0 0) 2 X.law ∧
    (∫ ω, X.shortfall 0 p ω ∂X.law) ≤ K*X.envelope 0 (1/8) t ∧
    Var[X.score 0 p 0 0; X.law] ≤ (K*X.envelope 0 (1/8) t)^2

lemma through_moment (h : LineInput.{v}) (hk : X.KernelInput) (hc : 0 < k)
    (ht : X.Tails k K 0 t l D ξ) (hp : p ∈ Icc 0 t) (hl : 0 < l) (hD : 0 < D) :
    MemLp (X.score 0 p 0 0) 2 X.law ∧
    (∫ ω, X.shortfall 0 p ω ∂X.law) ≤ tailMomentConstant k (2*K)*D ∧
    Var[X.score 0 p 0 0; X.law] ≤ (tailMomentConstant k (2*K)*D)^2 := by
  have hi := X.score_integrable h 0 p 0 0
  have hj : Integrable (fun ω => X.score 0 p 0 0 ω - p*X.speed 0) X.law :=
    hi.sub (integrable_const _)
  obtain ⟨ha,hb,hf,hv⟩ := tail_moments hj.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc hD (through_tail h hk ht hp hl hD)
  simp only [sq_abs] at hb hv
  have hm := (memLp_two_iff_integrable_sq hj.aestronglyMeasurable).mpr hb
  refine ⟨?_,?_,?_⟩
  · have he : MemLp (fun _ : Ω => p*X.speed 0) 2 X.law := memLp_const _
    simpa only [Pi.add_def,sub_add_cancel] using hm.add he
  · refine (integral_mono (X.flat_shortfall_integrable h p) ha ?_).trans hf
    exact fun ω => max_le ((neg_sub _ _).ge.trans (neg_le_abs _)) (abs_nonneg _)
  rw [← variance_sub_const hi.aestronglyMeasurable (p*X.speed 0)]
  exact (variance_le_expectation_sq hj.aestronglyMeasurable).trans hv

end Diagram

end TetrominoDeposition.Ages
