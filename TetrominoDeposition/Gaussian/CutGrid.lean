/-
Le Chen. Split the occupied grid at an arbitrary intervening block. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n d : ℕ} {K τ : ℝ} {D : ℝ≥0} {I : Finset ℤ} {x a b : ℤ}

/-- The cut can be in an empty stretch. The first and last occupied
sites witness nonemptiness on either side. -/
lemma cut_grid (hp : ProfileInput μ) (hw : Walk ν D)
    (hb : cutBound μ D n d τ K) (ht : 0 < τ) (hd : 1 ≤ d)
    (hs : I ⊆ Finset.Icc (-2*(n:ℤ)) n) (hv : ∀ i ∈ I, (d:ℤ) ∣ i)
    (ha : a ∈ I) (hb' : b ∈ I) (hx : (d:ℤ) ∣ x)
    (hax : a ≤ x) (hxb : x+d ≤ b) (f : ℤ → ℝ) :
    |cutMean μ ν n τ I f (x+d) - cutMean μ ν n τ I f x| ≤ K := by
  let L := I.filter fun i => i ≤ x
  let R := I.filter fun i => ¬ i ≤ x
  have hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hax⟩⟩
  have hR : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb',by omega⟩⟩
  have he : I = L ∪ R := (Finset.filter_union_filter_not_eq _ _).symm
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  refine cut_step hp hw hb ht hd ⟨a,ha⟩ hL hR he hdis
    (fun _ hi => (Finset.mem_filter.mp hi).2) ?_ ?_ f
  · intro i hi
    obtain ⟨hi,hle⟩ := Finset.mem_filter.mp hi
    have hv' := Int.le_of_dvd (show 0 < i-x by omega) (dvd_sub (hv i hi) hx)
    omega
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hi,hix⟩ := Finset.mem_filter.mp hi
  have hlo := (Finset.mem_Icc.mp (hs hi)).1
  have hhi := (Finset.mem_Icc.mp (hs hb')).2
  exact Finset.mem_Icc.mpr (by omega)

end TetrominoDeposition.Gaussian
