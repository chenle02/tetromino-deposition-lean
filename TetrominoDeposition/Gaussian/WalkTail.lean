/-
Le Chen. Independence of a walk displacement and the later profile. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkSegment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- The displacement uses the increments strictly before the right endpoint.
The profile relative to that endpoint uses only increments from there onwards. -/
lemma walk_tail_indep {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}
    (hw : Walk ν D) (x : ℤ) (d : ℕ) :
    IndepFun (fun Y : Profile ℝ => Y (x+d) - Y x)
      (fun (Y : Profile ℝ) (i : ℤ) => Y (max (x+d) i) - Y (x+d)) ν := by
  let b := x + (d : ℤ)
  let s := Finset.Ico x b
  let T := Ici b
  have hd : Disjoint (s : Set ℤ) T := by
    refine Set.disjoint_left.mpr fun i hi ht => ?_
    exact (show b ≤ i from ht).not_gt (Finset.mem_Ico.mp (show i ∈ Finset.Ico x b from hi)).2
  let t (i : ℤ) := Finset.Ico b (max b i)
  let j (i : ℤ) (k : t i) : T := ⟨k.val, (Finset.mem_Ico.mp k.property).1⟩
  let f (u : s → ℝ) := ∑ k ∈ s.attach, u k
  let g (u : T → ℝ) (i : ℤ) := ∑ k ∈ (t i).attach, u (j i k)
  have mf : Measurable f := Finset.measurable_fun_sum s.attach
    (f := fun k (u : s → ℝ) => u k) (fun k _ => measurable_pi_apply k)
  have mg : Measurable g := Measurable.of_eval fun i =>
    Finset.measurable_fun_sum (t i).attach
      (f := fun k (u : T → ℝ) => u (j i k)) (fun k _ => measurable_pi_apply (j i k))
  have h := hw.2.1.indepFun_set (s : Set ℤ) T hd (fun i => stepRecord_meas.eval (a := i))
  refine (h.comp mf mg).congr (Eventually.of_forall fun Y => ?_)
    (Eventually.of_forall fun Y => ?_)
  · exact (Finset.sum_attach s (stepRecord Y)).trans
      (walk_segment_sum Y x b (by unfold b; omega))
  · exact funext fun i => (Finset.sum_attach (t i) (stepRecord Y)).trans
      (walk_segment_sum Y b (max b i) (le_max_left _ _))

end TetrominoDeposition.Gaussian
