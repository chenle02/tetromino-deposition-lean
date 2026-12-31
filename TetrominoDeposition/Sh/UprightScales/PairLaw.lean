/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Two independent windows and oriented path
events. Book, Chapter 20. Adapted from Sh/Scales/PairLaw.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathField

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

lemma pair_prob (I : AnchorLayer.{u}) (H : Clocks P N)
    {E : Set (AnchorField × Past s)} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, P.real {u | (field N ω, past s (field N u)) ∈ E} ≤ f ω) :
    P.real {ω | (later s (field N ω), past s (field N ω)) ∈ E} ≤ ∫ ω, f ω ∂P := by
  let Y := field N
  let Z := fun ω => past s (Y ω)
  let Y' := fun ω => later s (Y ω)
  have hl := (fields I H).2.2.1 s
  have hm : AEMeasurable Z P :=
    (show Measurable (past s) by unfold Path.past; fun_prop).comp_aemeasurable hl.aemeasurable_snd
  have hi : IdentDistrib (fun ω => (Y' ω,Z ω)) (Prod.map Y Z) P (P.prod P) := by
    refine ⟨hl.aemeasurable_fst.prodMk hm,hl.aemeasurable_snd.prodMap hm,?_⟩
    rw [((fields I H).2.2.2 s).symm.map_prod_eq_prod_map_map hl.aemeasurable_fst hm,
      ← Measure.map_prod_map_of_aemeasurable _ _ hl.aemeasurable_snd hm,hl.map_eq]
  let S := Prod.map Y Z ⁻¹' E
  have hs : NullMeasurableSet S (P.prod P) := hi.aemeasurable_snd.nullMeasurableSet_preimage hE
  have hj : Integrable (S.indicator (fun _ => (1:ℝ))) (P.prod P) :=
    (integrable_indicator_iff₀ hs).mpr (integrable_const _)
  have he : (P.prod P).real S = ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂P.prod P := by
    rw [integral_indicator₀ hs,setIntegral_const,smul_eq_mul,mul_one]
  refine le_trans (le_of_eq (show _ = (P.prod P).real S from congrArg ENNReal.toReal (hi.measure_mem_eq hE))) ?_
  rw [he,integral_prod _ hj]
  refine integral_mono_ae hj.integral_prod_left hf ?_
  filter_upwards [h] with ω hw
  have hs' : NullMeasurableSet {u | (Y ω,Z u) ∈ E} P :=
    (aemeasurable_const.prodMk hm).nullMeasurableSet_preimage hE
  change (∫ u, {u | (Y ω,Z u) ∈ E}.indicator (fun _ => (1:ℝ)) u ∂P) ≤ f ω
  rw [integral_indicator₀ hs',setIntegral_const,smul_eq_mul,mul_one]
  exact hw

/-- Reach a specified displacement in the chosen direction at the same
time as a specified reward. Both thresholds are in physical units. -/
def reach (t : Time) (σ a b : ℝ) : Set AnchorField :=
  {X | ∃ x : ℤ, a ≤ σ*x ∧ X ∈ hit t x 0 b}

lemma reach_m (t : Time) (σ a b : ℝ) : MeasurableSet (reach t σ a b) := by
  simp only [reach,ofPred_exists,ofPred_and,ofPred_mem_eq]
  exact MeasurableSet.iUnion fun x =>
    MeasurableSet.inter (by by_cases h : a ≤ σ*(x:ℝ) <;> simp [h]) (hit_m _ _ _ _)

def joined (s r : Time) (σ a b : ℝ) : Set (AnchorField × Past s) :=
  {Y | ∃ x i : ℤ, let q := (Y.1 0 (initialWindow r)).1 x
                  0 ≤ q ∧ a ≤ σ*(x:ℝ) + σ*(i:ℝ) ∧
                    max 0 (b-q) ≤ (Y.2 x ⟨initialWindow s,le_rfl⟩).1 i}

lemma joined_m (s r : Time) (σ a b : ℝ) : MeasurableSet (joined s r σ a b) := by
  simp only [joined,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun i => MeasurableSet.inter
    (measurableSet_le measurable_const (by fun_prop)) (MeasurableSet.inter ?_ ?_)
  · by_cases h : a ≤ σ*(x:ℝ) + σ*(i:ℝ) <;> simp [h]
  · exact measurableSet_le (by fun_prop) (by fun_prop)

end TetrominoDeposition.Sh.UprightScales.Compare
