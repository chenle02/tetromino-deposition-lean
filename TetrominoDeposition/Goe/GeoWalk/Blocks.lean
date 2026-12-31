/- Le Chen. Independent disjoint sums and convergence of finite lists. The induction on events
adapts CountingPath/Blocks.lean to real entries. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Sample
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

variable {ι U S : Type} [MeasurableSpace U] [MeasurableSpace S]
  {P : Measure U} {Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private def selectSum (A J : Finset ℤ) (x : J → ℝ) :=
  ∑ j ∈ A, if h : j ∈ J then x ⟨j,h⟩ else 0

private lemma select_meas (A J : Finset ℤ) : Measurable (selectSum A J) := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases h : j ∈ J
  · simp only [dite_eq_left h]; exact measurable_pi_apply _
  · simp only [dite_eq_right h]; exact measurable_const

private lemma select_eq {A J : Finset ℤ} (h : A ⊆ J) (x : ℤ → ℝ) :
    selectSum A J (fun j => x j) = ∑ j ∈ A, x j :=
  Finset.sum_congr rfl fun _ hj => dite_eq_left (h hj)

lemma block_sums (X : ℤ → U → ℝ) (m : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (A : ι → Finset ℤ) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndepFun (fun i u => ∑ j ∈ A i, X j u) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    intro hm
    rw [Finset.set_biInter_insert, Finset.prod_insert h, ← ih (fun j hj =>
      hm j (Finset.mem_insert_of_mem hj))]
    let J := s.biUnion A
    have hJ : Disjoint (A i) J := (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hd (fun e => h (e ▸ hj))
    let E := selectSum (A i) (A i) ⁻¹' sets i
    let F := ⋂ j ∈ s, selectSum (A j) J ⁻¹' sets j
    have mE : MeasurableSet E := (select_meas _ _) (hm i (Finset.mem_insert_self _ _))
    have mF : MeasurableSet F := MeasurableSet.biInter s.countable_toSet fun j hj =>
      (select_meas _ _) (hm j (Finset.mem_insert_of_mem hj))
    have e := (hi.indepFun_finset _ _ hJ m).measure_inter_preimage_eq_mul E F mE mF
    have hE : (fun u => fun j : A i => X j u) ⁻¹' E =
        (fun u => ∑ j ∈ A i, X j u) ⁻¹' sets i := by
      ext u
      exact iff_of_eq (congrArg (· ∈ sets i)
        (select_eq (Finset.Subset.refl (A i)) (fun j => X j u)))
    have hF : (fun u => fun j : J => X j u) ⁻¹' F =
        ⋂ i ∈ s, (fun u => ∑ j ∈ A i, X j u) ⁻¹' sets i := by
      ext u
      simp only [F, mem_preimage, mem_iInter]
      exact forall_congr' fun j => forall_congr' fun hj => iff_of_eq
        (congrArg (· ∈ sets j) (select_eq (J := J) (A := A j)
          (fun _ hk => Finset.mem_biUnion.mpr ⟨j,hj,hk⟩) fun b => X b u))
    rw [hE,hF] at e
    exact e

lemma finite_limit [Fintype ι] {X : ℕ → U → ι → ℝ} {Y : S → ι → ℝ}
    (h : ∀ i, TendstoInDistribution (fun n u => X n u i) atTop (fun s => Y s i)
      (fun _ => P) Q)
    (hi : ∀ n, iIndepFun (fun i u => X n u i) P) (hj : iIndepFun (fun i s => Y s i) Q) :
    TendstoInDistribution X atTop Y (fun _ => P) Q := by
  have mx (n : ℕ) (i : ι) := (h i).forall_aemeasurable n
  have my (i : ι) := (h i).aemeasurable_limit
  refine ⟨fun n => aemeasurable_pi_iff.mpr (mx n), aemeasurable_pi_iff.mpr my, ?_⟩
  let U' (n : ℕ) (i : ι) : ProbabilityMeasure ℝ :=
    (P.map (fun u => X n u i)).toProbabilityMeasure
  let S' (i : ι) : ProbabilityMeasure ℝ :=
    (Q.map (fun s => Y s i)).toProbabilityMeasure
  have hu : Tendsto U' atTop (𝓝 S') := tendsto_pi_nhds.mpr fun i => (h i).tendsto
  have ht := (ProbabilityMeasure.continuous_pi (α := fun _ : ι => ℝ)).continuousAt.tendsto.comp hu
  convert ht using 1
  · funext n
    apply Subtype.ext
    exact (hi n).map_fun_eq_pi_map (mx n)
  · congr 1
    apply Subtype.ext
    exact hj.map_fun_eq_pi_map my

end TetrominoDeposition.Goe.Geo.Tilt
