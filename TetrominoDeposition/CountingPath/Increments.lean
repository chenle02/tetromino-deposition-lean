/-
Every finite list of observations can be computed on its finite grid.
The resulting order statement is almost sure for each fixed pair.
-/
module

public import TetrominoDeposition.CountingPath.Construction
public import TetrominoDeposition.CountingPath.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.CountingPath

lemma grid_map (T : Grid) {E : Type*} [MeasurableSpace E] (f : (T → ℕ) → E) :
    raw.map (fun x : Record => f (fun i => x i)) =
      (noise T).map (fun x => f (observe T x)) := by
  have h := congrArg (Measure.map f) (raw_map T)
  erw [Measure.map_map (measurable_of_countable f) (Finset.measurable_restrict T
    (X := fun _ => ℕ)), Measure.map_map (measurable_of_countable f) (measurable_observe T)] at h
  exact h

lemma grid_ae (T : Grid) (p : (T → ℕ) → Prop) (h : ∀ x, p (observe T x)) :
    ∀ᵐ x ∂raw, p (fun i => x i) := by
  apply ae_of_ae_map (p := p) (Finset.measurable_restrict T (X := fun _ => ℕ)).aemeasurable
  erw [raw_map T, ae_map_iff (measurable_observe T).aemeasurable (Set.to_countable _).measurableSet]
  exact Eventually.of_forall h

lemma raw_zero : ∀ᵐ x ∂raw, x 0 = 0 :=
  grid_ae {0} (fun y => y ⟨0, by simp⟩ = 0) fun x => count_zero _ x

lemma raw_le {s t : ℝ≥0} (h : s ≤ t) : ∀ᵐ x ∂raw, x s ≤ x t :=
  grid_ae {s, t} (fun y => y ⟨s, by simp⟩ ≤ y ⟨t, by simp⟩) fun x => count_mono _ x h

theorem raw_increment {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun x : Record => x t - x s) (poissonMeasure (t - s)) raw := by
  refine ⟨((measurable_pi_apply t).sub (measurable_pi_apply s)).aemeasurable, ?_⟩
  let T : Grid := {s, t}
  have hs : s ∈ T := by simp [T]
  have ht : t ∈ T := by simp [T]
  refine (grid_map T (fun y => y ⟨t, ht⟩ - y ⟨s, hs⟩)).trans ?_
  change (noise T).map (fun x => count T x t - count T x s) = _
  simp_rw [count_sub T _ h]
  have hl := total_law T (cells T s t)
  rw [interval_length T (.inr hs) ht h] at hl
  exact hl.map_eq

lemma grid_indep {ι : Type*} [Fintype ι] (T : Grid) (f : ι → (T → ℕ) → ℕ)
    (h : iIndepFun (fun i x => f i (observe T x)) (noise T)) :
    iIndepFun (fun i (x : Record) => f i (fun j => x j)) raw := by
  have hm : Measurable (fun x : Record => fun j : T => x j) :=
    Finset.measurable_restrict T (X := fun _ => ℕ)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    ((measurable_of_countable (f i)).comp hm).aemeasurable)).mpr
  simp only [Function.comp_def]
  rw [grid_map T (fun y i => f i y)]
  simp_rw [fun i => grid_map T (f i)]
  exact h.map_fun_eq_pi_map (fun i =>
    ((measurable_of_countable (f i)).comp (measurable_observe T)).aemeasurable)

theorem raw_independent : HasIndepIncrements (fun t x => x t) raw := by
  intro n t ht
  let T := Finset.univ.image t
  let u : Fin (n+1) → T := fun i => ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  let b := fun i : Fin n => cells T (t i.castSucc) (t i.succ)
  have aux : ∀ i j : Fin n, i < j → Disjoint (b i) (b j) :=
    fun _ _ hij => cells_disjoint (ht (Fin.succ_le_castSucc_iff.mpr hij))
  have hd : Pairwise (fun i j => Disjoint (b i) (b j)) :=
    fun i j hij => hij.lt_or_gt.elim (aux i j) fun h => (aux j i h).symm
  refine grid_indep T (fun (i : Fin n) y => y (u i.succ) - y (u i.castSucc)) ?_
  refine iIndepFun.congr (f := fun i => total (b i)) ?_ (blocks_indep T b hd)
  intro i
  exact Eventually.of_forall fun x => (count_sub T x (ht (Fin.castSucc_le_succ i))).symm

end TetrominoDeposition.CountingPath
