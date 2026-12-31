/-
Le Chen. Conditioning on the counts at the fixed times. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SlotMean
public import TetrominoDeposition.Ring.SplitClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] programSpace programSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : ℕ} [NeZero M] {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : unitInterval}
  {N : Ω → Counts} {B : Ω → Cell.Bits} {U : Ω → JarRows M}

lemma program_integrable {Z : Ω → ℕ → Slot M} (hm : Measurable Z)
    (A : Set (ZMod M)) (F : List (Letter M) → ℝ) (hb : ∀ w, 0 ≤ F w ∧ F w ≤ 1)
    (Q : Measure (Program M)) [IsProbabilityMeasure Q] :
    Integrable (fun p => ∫ ω, F (fill A p (Z ω)) ∂P) Q := by
  refine range_integrable (measurable_of_countable _) fun p => ?_
  refine ⟨integral_nonneg (fun _ => (hb _).1),?_⟩
  have hi := range_integrable (P := P) ((fill_meas A p F).comp hm) (fun _ => hb _)
  exact (integral_mono hi (integrable_const (1:ℝ)) (fun _ => (hb _).2)).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

def fixedProgram (T : Time) (D : List (Background M)) (n : Counts) :=
  program (total (sites M n)) T 0 D

lemma program_probability (h : SplitInputs θ μ P N B U)
    (T : Time) (A : Set (ZMod M)) (D : List (Background M))
    (v : Option Visit) (f g : Surface M) (s : ℝ) :
    let E := {ω | wins v f g s (pairedWord A T D (N ω) (B ω) (U ω))}
    let Y := fun ω => choices (N ω) (B ω) (U ω)
    MeasurableSet E ∧ P.real E =
      ∫ p, ∫ ω, prize v f g s (fill A p (Y ω)) ∂P ∂P.map (fixedProgram T D ∘ N) := by
  intro E Y
  let X := fixedProgram T D ∘ N
  let F := fun p z => prize v f g s (fill A p z)
  obtain ⟨mk,hy,hi⟩ := choices_law h
  have mx : Measurable X := (program_meas T D).comp mk
  have m : Measurable (uncurry F) := measurable_from_prod_countable_right fun p =>
    fill_meas A p (prize v f g s)
  have hh : IndepFun X Y P := hi.comp (program_meas T D) measurable_id
  have hf : Measurable (fun ω => F (X ω) (Y ω)) := m.comp (mx.prodMk hy.1)
  have he : E = {ω | F (X ω) (Y ω) = 1} := by
    ext ω
    simp [E,F,prize,pairedWord,X,fixedProgram,Y]
  have me : MeasurableSet E := he ▸ hf (measurableSet_singleton 1)
  refine ⟨me,?_⟩
  have hd : E.indicator (1 : Ω → ℝ) = fun ω => F (X ω) (Y ω) := by
    ext ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      rw [he] at hω
      exact Eq.symm hω
    · rw [indicator_of_notMem hω]
      exact (ite_eq_right hω).symm
  rw [← integral_indicator_one me,hd]
  refine (independent_average mx (hasLaw_map (hy.1.aemeasurable (μ := P))) hh m
    (fun p z => prize_bounds _ _ _ _ _)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact integral_map hy.1.aemeasurable (fill_meas A p (prize v f g s)).aestronglyMeasurable

end TetrominoDeposition.Ring
