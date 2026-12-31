module

public import TetrominoDeposition.Cell.HitLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Regroup any disjoint subfamilies of an independent array. The sizes
and even the types of the coordinate sets may vary between rows. -/
lemma regroup {Ω I J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → J → E}
    (mb : Measurable B) (hi : iIndepFun (fun j ω => B ω j) P)
    {K : I → Type*} (g : (i : I) → K i → J)
    (hg : Injective (fun p : Σ i, K i => g p.1 p.2)) :
    iIndepFun (fun i ω k => B ω (g i k)) P := by
  let μ (i : I) (k : K i) := P.map (fun ω => B ω (g i k))
  have m₁ : Measurable (fun ω (p : Σ i, K i) => B ω (g p.1 p.2)) :=
    Measurable.of_eval fun _ => mb.eval
  have m₂ : ∀ i, Measurable (fun ω k => B ω (g i k)) :=
    fun _ => Measurable.of_eval fun _ => mb.eval
  have h : ∀ i, HasLaw (fun ω k => B ω (g i k)) (Measure.infinitePi (μ i)) P := by
    intro i
    have hgi : Injective (g i) := by
      intro a b hab
      exact Sigma.mk.inj_iff.mp (hg (a₁ := ⟨i,a⟩) (a₂ := ⟨i,b⟩) hab) |>.2 |> eq_of_heq
    exact ⟨(m₂ i).aemeasurable, (hi.precomp hgi).map_fun_eq_infinitePi_map fun _ => mb.eval⟩
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi h
    (Measurable.of_eval m₂).aemeasurable).2 ?_
  let e := MeasurableEquiv.piCurry (fun i (_ : K i) => E)
  have he : HasLaw e (Measure.infinitePi fun i => Measure.infinitePi (μ i))
      (Measure.infinitePi (fun p => μ p.1 p.2)) :=
    ⟨e.measurable.aemeasurable, Measure.infinitePi_map_piCurry μ⟩
  exact he.comp ⟨m₁.aemeasurable,
    (hi.precomp hg).map_fun_eq_infinitePi_map fun _ => mb.eval⟩

end TetrominoDeposition.Cell
