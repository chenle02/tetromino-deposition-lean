/-
Le Chen. Counting failures in one shell by a farthest failed radius. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Single

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open scoped Classical

def countAt (R : Finset ℕ) (ρ Z : ℝ) (I : Band) (x : ℕ → ℝ) : ℕ :=
  (R.filter fun j => allowance ρ Z I j < x j).card

def weight (A : ℝ) (I : Band) (j : ℕ) :=
  Real.exp (A * (2 * (gap (level I) j : ℝ) + 1))

def factor (R : Finset ℕ) (ρ Z A : ℝ) (I : Band) (x : ℕ → ℝ) : ℝ :=
  Real.exp (A * countAt R ρ Z I x)

def vector (U : Readers) (D : ℝ) (I : Band) (z : Copies) (j : ℕ) : ℝ :=
  value U D I j z

lemma measurable_factor (R : Finset ℕ) (ρ Z A : ℝ) (I : Band) :
    Measurable (factor R ρ Z A I) := by
  have h : Measurable (countAt R ρ Z I) := by
    unfold countAt
    simp only [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const
  unfold factor
  fun_prop

lemma radius_card (F : Finset ℕ) (l : ℕ) (hne : F.Nonempty) :
    ∃ j ∈ F, F.card ≤ 2 * gap l j + 1 := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (gap l) hne
  refine ⟨j,hj,?_⟩
  have hs : F ⊆ Finset.Icc (l - gap l j) (l + gap l j) := by
    intro i hi
    have h := hmax i hi
    rw [Finset.mem_Icc]
    unfold gap at *
    omega
  apply (Finset.card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

lemma factor_bound (R : Finset ℕ) (ρ Z D A : ℝ) (hA : 0 ≤ A) (I : Band)
    (U : Readers) (z : Copies) :
    factor R ρ Z A I (vector U D I z) ≤
      1 + ∑ j ∈ R, (test U ρ Z D I j)ᶜ.indicator (fun _ => weight A I j) z := by
  let F := R.filter fun j => allowance ρ Z I j < vector U D I z j
  have hn : ∀ j ∈ R, 0 ≤ (test U ρ Z D I j)ᶜ.indicator (fun _ => weight A I j) z :=
    fun _ _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  change Real.exp (A * (F.card:ℝ)) ≤ _
  by_cases h : F.Nonempty
  · obtain ⟨j,hj,hk⟩ := radius_card F (level I) h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    have ht : z ∈ (test U ρ Z D I j)ᶜ := not_le.mpr h2
    have hsum := Finset.single_le_sum hn h1
    rw [indicator_of_mem ht] at hsum
    refine le_trans ?_ (hsum.trans (le_add_of_nonneg_left zero_le_one))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hA
    exact_mod_cast hk
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using Finset.sum_nonneg hn

end TetrominoDeposition.Shells.Variables
