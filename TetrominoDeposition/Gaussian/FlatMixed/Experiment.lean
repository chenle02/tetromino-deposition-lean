/-
Le Chen. Combinatorics of the listed experiments of `FlatSide`: sites in
increasing order, the `allowed` condition from explicit real bounds, and
the list translation that brings the maximum site to zero. No probability.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Gaussian

open Graphical Cell

universe u

namespace FlatProof

lemma experiment_site_mem (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ)
    (i : Fin A.card) : (FlatSide.experiment A hA f j).site i ∈ A :=
  (A.orderIsoOfFin rfl i).2

lemma exists_experiment_site (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ)
    (a : ℤ) (ha : a ∈ A) : ∃ i, (FlatSide.experiment A hA f j).site i = a := by
  obtain ⟨i, hi⟩ := (A.orderIsoOfFin rfl).surjective ⟨a, ha⟩
  exact ⟨i, congrArg Subtype.val hi⟩

lemma zero_mem_of_max' {A : Finset ℤ} (hA : A.Nonempty) (h : A.max' hA = 0) : (0 : ℤ) ∈ A := by
  rw [← h]
  exact A.max'_mem hA

/-- Sufficient real bounds for `(experiment A hA f j).allowed`: all sites are
in `[-m, 0]` with maximum zero, `0 < j`, and the cut `j` is at least the
lower gap bound with `j + m` below the upper gap bound. -/
lemma experiment_allowed_of_bounds {A : Finset ℤ} (hA : A.Nonempty) {f : ℤ → ℝ} {j : ℤ}
    {n W g : ℝ} {m : ℕ}
    (hsub : A ⊆ Finset.Icc (-(m : ℤ)) 0) (hmax : A.max' hA = 0) (hj : 0 < j)
    (hlo : n ^ (-g) * W / 4 ≤ (j : ℝ)) (hup : (j : ℝ) + (m : ℝ) ≤ 4 * n ^ g * W) :
    (FlatSide.experiment A hA f j).allowed n W g := by
  constructor
  · refine Or.inr ?_
    exact exists_experiment_site A hA f j 0 (zero_mem_of_max' hA hmax)
  · intro i
    have hmem := experiment_site_mem A hA f j i
    have hIcc := Finset.mem_Icc.mp (hsub hmem)
    have hsite0 : ((FlatSide.experiment A hA f j).site i : ℝ) ≤ 0 := by
      exact_mod_cast hIcc.2
    have hsiteR : (-(m : ℝ)) ≤ ((FlatSide.experiment A hA f j).site i : ℝ) := by
      exact_mod_cast hIcc.1
    refine ⟨?_, ?_, ?_⟩
    · change (FlatSide.experiment A hA f j).site i < j
      omega
    · change n ^ (-g) * W / 4 ≤ (j : ℝ) - ((FlatSide.experiment A hA f j).site i : ℝ)
      linarith only [hlo, hsite0]
    · change (j : ℝ) - ((FlatSide.experiment A hA f j).site i : ℝ) ≤ 4 * n ^ g * W
      linarith only [hup, hsiteR]

/-- Reference singleton `{0}` is `allowed` for `0 < j` once its single gap `j`
lies between the lower and upper bounds. -/
lemma reference_allowed_of_bounds {n W g : ℝ} {j : ℤ}
    (hj : 0 < j) (hlo : n ^ (-g) * W / 4 ≤ (j : ℝ)) (hup : (j : ℝ) ≤ 4 * n ^ g * W) :
    (FlatSide.experiment {0} (Finset.singleton_nonempty 0) (fun _ => 0) j).allowed n W g := by
  have hsub : ({0} : Finset ℤ) ⊆ Finset.Icc (0 : ℤ) 0 := by simp
  have hmax : ({0} : Finset ℤ).max' (Finset.singleton_nonempty 0) = 0 := by simp
  have h := experiment_allowed_of_bounds (A := ({0} : Finset ℤ)) (f := fun _ => 0) (n := n) (W := W) (g := g)
    (m := 0) (Finset.singleton_nonempty 0) hsub hmax hj (by simpa using hlo) (by simpa using hup)
  exact h

lemma offered_singleton_zero (Y : Profile ℝ) :
    offered {0} (Finset.singleton_nonempty 0) (fun _ => 0) Y = Y 0 := by
  simp [offered]

/-- Translate list `I` by `-t` and offers by `t` (so `f' a = f (a + t)`):
for the profile `Y` shifted by `t`, the offered maximum equals that of the
original list. -/
lemma offered_shift_image (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (t : ℤ)
    (Y : Profile ℝ) :
    offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t))
        (fun a => Y (a + t)) =
      offered I hI f Y := by
  unfold offered
  rw [Finset.sup'_image]
  congr 1
  funext i
  simp only [Function.comp_apply, sub_add_cancel]

/-- For `t = max' I` with `I ⊆ [-m, 0]`, the shifted list lies in `[-m, 0]`
and has maximum `0`. -/
lemma shifted_list_subset_and_max {I : Finset ℤ} (hI : I.Nonempty) {m : ℕ}
    (hsub : I ⊆ Finset.Icc (-(m : ℤ)) 0) :
    let t := I.max' hI
    I.image (fun i => i - t) ⊆ Finset.Icc (-(m : ℤ)) 0 ∧
      (I.image (fun i => i - t)).max' (hI.image _) = 0 := by
  dsimp only
  have ht0 : (I.max' hI : ℤ) ≤ 0 := by
    apply Finset.max'_le
    intro b hb
    exact (Finset.mem_Icc.mp (hsub hb)).2
  have h0mem : (0 : ℤ) ∈ I.image (fun i => i - I.max' hI) := by
    refine Finset.mem_image.mpr ⟨I.max' hI, I.max'_mem hI, ?_⟩
    omega
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hlo_i, hhi_i⟩ := Finset.mem_Icc.mp (hsub hi)
    have hile : i ≤ I.max' hI := Finset.le_max' I i hi
    rw [Finset.mem_Icc]
    omega
  · apply le_antisymm
    · apply Finset.max'_le
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hi0 := (Finset.mem_Icc.mp (hsub hi)).2
      have hile : i ≤ I.max' hI := Finset.le_max' I i hi
      omega
    · exact Finset.le_max' _ 0 h0mem

end FlatProof

end TetrominoDeposition.Gaussian
