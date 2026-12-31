module

public import TetrominoDeposition.Cell.Regroup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type} {α : unitInterval} {B : Ω → ℕ → Bool}

def blockTotal (n : ℕ) (v : Fin n → Bool) :=
  hits (fun k => if hk : k < n then v ⟨k,hk⟩ else false) 0 n

lemma blockTotal_eq (n l : ℕ) (b : ℕ → Bool) :
    blockTotal n (fun j => b (l+j.val)) = hits b l n := by
  unfold blockTotal hits
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  simp [Finset.mem_range.mp hk]

lemma hits_indep (mb : Measurable B) (hi : iIndepFun (fun k ω => B ω k) P)
    (l n : ι → ℕ) (hd : Pairwise fun i j =>
      Disjoint (Finset.Ico (l i) (l i + n i)) (Finset.Ico (l j) (l j + n j))) :
    iIndepFun (fun i ω => hits (B ω) (l i) (n i)) P := by
  let g (i : ι) (j : Fin (n i)) := l i + j.val
  have mem : ∀ i j, g i j ∈ Finset.Ico (l i) (l i + n i) := fun i j =>
    Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  have inj : Injective (fun p : Σ i, Fin (n i) => g p.1 p.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ (e : g i a = g j b)
    have : i = j := by
      by_contra h
      exact Finset.disjoint_left.mp (hd h) (mem i a) (e.symm ▸ mem j b)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel e))
  have hs := (regroup mb hi g inj).comp (fun i => blockTotal (n i))
    (fun _ => measurable_of_countable _)
  simpa only [comp_def, g, blockTotal_eq] using hs

lemma hits_joint [Fintype ι] (mb : Measurable B) (hi : iIndepFun (fun k ω => B ω k) P)
    (hb : ∀ k, HasLaw (fun ω => B ω k) (bernoulliMeasure true false α) P)
    (l n : ι → ℕ) (hd : Pairwise fun i j =>
      Disjoint (Finset.Ico (l i) (l i + n i)) (Finset.Ico (l j) (l j + n j))) :
    P.map (fun ω i => hits (B ω) (l i) (n i)) = Measure.pi (fun i => binomial (n i) α) := by
  refine ((hits_indep mb hi l n hd).map_fun_eq_pi_map
    (fun i => (hits_law mb hi hb (l i) (n i)).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i => (hits_law mb hi hb (l i) (n i)).map_eq)

end TetrominoDeposition.Cell
