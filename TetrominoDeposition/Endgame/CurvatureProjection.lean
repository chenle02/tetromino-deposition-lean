/-
Le Chen. The segment increment is independent of the residual step record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureWalk
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

def step (i : ℤ) (X : Profile ℝ) := Gaussian.stepRecord X i

def total (I : Finset ℤ) := ∑ i ∈ I, step i

def coeff (I : Finset ℤ) (i : ℤ) : ℝ := if i ∈ I then (I.card : ℝ)⁻¹ else 0

def rest (I : Finset ℤ) (i : ℤ) (X : Profile ℝ) := step i X - coeff I i * total I X

lemma step_meas (i : ℤ) : Measurable (step i) := Gaussian.stepRecord_meas.eval

lemma total_meas (I : Finset ℤ) : Measurable (total I) := by
  simpa only [total, ← Finset.sum_apply] using (Finset.measurable_sum I fun i _ => step_meas i)

lemma rest_meas (I : Finset ℤ) (i : ℤ) : Measurable (rest I i) :=
  (step_meas i).sub (measurable_const.mul (total_meas I))

omit [IsProbabilityMeasure ν] in
lemma step_gaussian (hw : Gaussian.Walk ν d) : IsGaussianProcess step ν := by
  refine ⟨fun I => ?_⟩
  have hi : iIndepFun (fun i : I => step i) ν :=
    hw.2.1.precomp (g := fun i : I => i.val) Subtype.val_injective
  exact hi.hasGaussianLaw (fun i => (hw.2.2 i.val).hasGaussianLaw)

omit [IsProbabilityMeasure ν] in
lemma rest_gaussian (hw : Gaussian.Walk ν d) (I : Finset ℤ) :
    IsGaussianProcess (Sum.elim (rest I) (fun _ : Unit => total I)) ν := by
  refine (step_gaussian hw).of_isGaussianProcess ?_
  rintro (i | _)
  · let K := insert i I
    let j (k : I) : K := ⟨k, Finset.mem_insert_of_mem k.property⟩
    let L : (K → ℝ) →L[ℝ] ℝ :=
            { toFun := fun x => x ⟨i, Finset.mem_insert_self ..⟩ -
                    coeff I i * ∑ k ∈ I.attach, x (j k)
              map_add' := by intros; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
              map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]; ring }
    refine ⟨K, L, fun X => ?_⟩
    change step i X - coeff I i * total I X =
      step i X - coeff I i * ∑ k ∈ I.attach, step k X
    rw [total, Finset.sum_apply, Finset.sum_attach I (fun i => step i X)]
  · refine ⟨I, { toFun := fun x => ∑ i ∈ I.attach, x i
                 map_add' := by simp [Finset.sum_add_distrib]
                 map_smul' := by simp [Finset.mul_sum] }, ?_⟩
    intro X
    change total I X = ∑ k ∈ I.attach, step k X
    simp only [total, Finset.sum_apply, Finset.sum_attach I (fun i => step i X)]

lemma step_total (hw : Gaussian.Walk ν d) (I : Finset ℤ) (i : ℤ) :
    covariance (step i) (total I) ν = if i ∈ I then (d : ℝ) else 0 := by
  have hm (j : ℤ) : MemLp (step j) 2 ν := (hw.2.2 j).hasGaussianLaw.memLp_two
  have he (j : ℤ) : covariance (step i) (step j) ν = if i = j then (d : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      have hl : HasLaw (step i) (gaussianReal 0 d) ν := hw.2.2 i
      rw [ite_eq_left rfl, covariance_self hl.aemeasurable, ← variance_id_map hl.aemeasurable,
        hl.map_eq, variance_id_gaussianReal]
    · rw [ite_eq_right h]
      exact (hw.2.1.indepFun h).covariance_eq_zero (hm i) (hm j)
  unfold total
  rw [covariance_sum_right' (fun j _ => hm j) (hm i)]
  simp_rw [he]
  simp

lemma rest_total (hw : Gaussian.Walk ν d) (I : Finset ℤ) (i : ℤ) :
    covariance (rest I i) (total I) ν = 0 := by
  have hm (j : ℤ) : MemLp (step j) 2 ν := (hw.2.2 j).hasGaussianLaw.memLp_two
  have ht : MemLp (total I) 2 ν := memLp_finsetSum' I fun j _ => hm j
  have hh : covariance (total I) (total I) ν = I.card * (d : ℝ) := by
    change covariance (∑ j ∈ I, step j) (total I) ν = _
    rw [covariance_sum_left' (s := I) (fun j _ => hm j) ht]
    refine (Finset.sum_congr rfl (g := fun _ => (d : ℝ))
      (fun j hj => (step_total hw I j).trans (ite_eq_left hj))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  unfold rest
  rw [covariance_fun_sub_left (hm i) (ht.const_mul _) ht, covariance_const_mul_left,
    step_total hw, hh, coeff]
  split
  · rename_i hi
    have hn : (I.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    field_simp
    ring
  · simp

lemma projection (hw : Gaussian.Walk ν d) (I : Finset ℤ) :
    IndepFun (fun X i => rest I i X) (total I) ν := by
  have hi := (rest_gaussian hw I).indepFun_of_covariance_eq_zero
    (fun i => (rest_meas I i).aemeasurable) (fun _ => (total_meas I).aemeasurable)
    (fun i _ => rest_total hw I i)
  exact hi.comp measurable_id (measurable_pi_apply ())

end TetrominoDeposition.Endgame.Curvature
