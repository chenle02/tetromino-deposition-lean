/-
Le Chen. Recover the local profile from bonds with both ends in the window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

def spanSum (U : Profile ℝ) (i j : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (j-i).toNat, U (i + k)

def fromBonds (y : ℤ) (U : Profile ℝ) : Profile ℝ :=
  fun j => if y ≤ j then spanSum U y j else -spanSum U j y

def bondsOn (r : ℝ) (y : ℤ) (U X : Profile ℝ) : Prop :=
  ∀ i, distance i y ≤ r → distance (i+1) y ≤ r → U i = X (i+1) - X i

lemma spanSum_eq {U : Profile ℝ} (he : bondsOn r y U X)
    (hi : distance i y ≤ r) (hj : distance x y ≤ r) (hle : i ≤ x) :
    spanSum U i x = X x - X i := by
  have hm (j : ℤ) (ha : i ≤ j) (hb : j ≤ x) : distance j y ≤ r := by
    unfold distance at *
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith [hi.1,hj.2,(show (i:ℝ) ≤ j by exact_mod_cast ha),
      (show (j:ℝ) ≤ x by exact_mod_cast hb)]
  unfold spanSum
  refine Eq.trans (b := ∑ k ∈ Finset.range (x-i).toNat,
    (X (i + ((k+1 : ℕ) : ℤ)) - X (i + k))) (Finset.sum_congr rfl ?_) ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [he _ (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))]
    simp [add_assoc]
  · rw [Finset.sum_range_sub (fun k : ℕ => X (i + k))]
    rw [show i + ((x-i).toNat:ℤ) = x by omega]
    simp

lemma fromBonds_eq {U : Profile ℝ} (hr : 0 ≤ r) (he : bondsOn r y U X)
    (hi : distance i y ≤ r) : X i - X y = fromBonds y U i := by
  have hy : distance y y ≤ r := by simpa [distance] using hr
  unfold fromBonds
  split
  · next h => exact (spanSum_eq he hy hi h).symm
  · next h => rw [spanSum_eq he hi hy (le_of_not_ge h), neg_sub]

lemma fromBonds_meas (y : ℤ) : Measurable (fromBonds y) := by
  apply Measurable.of_eval
  intro i
  simp only [fromBonds]
  split
  · exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  · apply Measurable.neg
    exact Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

end TetrominoDeposition.Endgame
