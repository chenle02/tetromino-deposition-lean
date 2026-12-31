/-
Le Chen. Passage of the fresh gradient estimate to a flat local limit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryLimit
public import TetrominoDeposition.Ages.StationaryFresh
public import TetrominoDeposition.Ages.StationaryProfile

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

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

lemma stationary_gradient (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GradientInput a H) (ha : 0 < a) (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (ht : 0 ≤ t) (hb : ∀ r : ℝ, t ≤ r → X.ageDistance 0 r t ≤ B) :
    (∫ z, |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|
      ∂ν.prod X.law) ≤ B := by
  refine stationary_limit (F := X.freshError t) h hl ?_ (fun _ => abs_nonneg _)
    ?_ (freshError_local h hk t) (stationary_error_integrable h hl hv ht) ?_
  · intro P
    have he (i : ℤ) : Measurable (fun ω => X.evolve t P ω i) :=
      (X.evolve_joint t i).comp (measurable_const.prodMk measurable_id)
    have hj := ((hg 0 (by simpa only [abs_zero] using ha.le)).1 t ht).1.aemeasurable
    exact continuous_abs.measurable.comp_aemeasurable (((he 1).sub (he 0)).aemeasurable.sub hj)
  · filter_upwards [hk.1] with ω hω
    have he := evolve_continuous h hω.1 hω.2 t
    have hj : Continuous (fun _ : Profile ℝ => X.gradient 0 t 0 0 ω) := continuous_const
    exact (((he 1).sub (he 0)).sub hj).abs
  intro s hs
  obtain ⟨hi,he⟩ := stationary_fresh h hk hg ha ht hs
  exact ⟨hi,he.trans_le (hb (s+t) (le_add_of_nonneg_left hs))⟩

end Diagram

end TetrominoDeposition.Ages
