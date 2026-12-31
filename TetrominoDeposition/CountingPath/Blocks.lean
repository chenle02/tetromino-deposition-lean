/-
Product Poisson variables and the independence of sums over disjoint cells.
-/
module

public import TetrominoDeposition.CountingPath.Grid
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.CountingPath

/-- Only coordinates at grid points with positive length carry randomness. -/
def noise (T : Grid) : Measure Record :=
  Measure.infinitePi fun i => poissonMeasure (rate T i)

instance (T : Grid) : IsProbabilityMeasure (noise T) := by
  unfold noise
  infer_instance

lemma noise_indep (T : Grid) : iIndepFun (fun i (x : Record) => x i) (noise T) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma noise_law (T : Grid) (i : ℝ≥0) :
    HasLaw (fun x : Record => x i) (poissonMeasure (rate T i)) (noise T) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

lemma zero_rate : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n with
  | zero => simp [poissonMeasure_singleton]
  | succ n => simp [poissonMeasure_singleton, indicator]

def total (s : Grid) (x : Record) := ∑ i ∈ s, x i

lemma measurable_total (s : Grid) : Measurable (total s) :=
  s.measurable_sum (f := fun i (x : Record) => x i) fun i _ => measurable_pi_apply i

lemma total_law (T s : Grid) :
    HasLaw (total s) (poissonMeasure (∑ i ∈ s, rate T i)) (noise T) := by
  have he : total s = ∑ i ∈ s, fun x : Record => x i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  clear he
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_rate]
    exact ⟨measurable_const.aemeasurable, by
      change (noise T).map (fun _ => (0 : ℕ)) = _
      rw [Measure.map_const, measure_univ, one_smul]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((noise_indep T).indepFun_finsetSum_of_notMem
      (fun j => measurable_pi_apply j) hi).symm.hasLaw_add_poissonMeasure (noise_law T i) ih

/-- Extend a tuple by zero for evaluating events supported by a finite block. -/
def pad (s : Grid) (y : s → ℕ) (i : ℝ≥0) := if h : i ∈ s then y ⟨i, h⟩ else 0

lemma total_pad (s b : Grid) (h : b ⊆ s) (x : Record) :
    total b (pad s (fun i => x i)) = total b x :=
  Finset.sum_congr rfl fun i hi => by simp [pad, h hi]

/-- The intersection of all earlier events only sees their union of coordinates. -/
lemma blocks_indep {ι : Type*} (T : Grid) (b : ι → Grid)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j))) :
    iIndepFun (fun i => total (b i)) (noise T) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    let u := s.biUnion b
    have hdu : Disjoint (b i) u := (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hd (fun e => hi (e ▸ hj))
    let A : Set (b i → ℕ) := {y | total (b i) (pad (b i) y) ∈ sets i}
    let B : Set (u → ℕ) := {y | ∀ j ∈ s, total (b j) (pad u y) ∈ sets j}
    have hA : (fun x : Record => fun j : b i => x j) ⁻¹' A = total (b i) ⁻¹' sets i := by
      ext x
      exact iff_of_eq (congrArg (· ∈ sets i) (total_pad _ _ (Finset.Subset.refl _) x))
    have hB : (fun x : Record => fun j : u => x j) ⁻¹' B =
        ⋂ j ∈ s, total (b j) ⁻¹' sets j := by
      ext x
      simp only [mem_preimage, B, mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun j => forall_congr' fun hj =>
        iff_of_eq (congrArg (· ∈ sets j) (total_pad u (b j)
          (fun _ hk => Finset.mem_biUnion.mpr ⟨j, hj, hk⟩) x))
    rw [← hA, ← hB]
    exact ((noise_indep T).indepFun_finset _ _ hdu (fun j => measurable_pi_apply j)
      ).measure_inter_preimage_eq_mul A B (to_countable _).measurableSet
        (to_countable _).measurableSet

end TetrominoDeposition.CountingPath
