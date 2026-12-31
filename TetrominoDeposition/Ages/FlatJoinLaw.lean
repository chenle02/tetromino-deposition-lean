/-
Le Chen. Two independent flat scores below the score of the joined interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.JoinPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {P : Measure Ω} {S : ℤ → Ω → ℝ} {Z : Ω → ℝ × ℤ}

/-- Independence of each fixed site is enough. No joint independence of
the earlier score profile is needed. -/
private lemma selected_inter (hz : AEMeasurable Z P)
    (hs : ∀ i, IdentDistrib (S i) (S 0) P P) (hi : ∀ i, IndepFun (S i) Z P)
    {s t : Set ℝ} (h₁ : MeasurableSet s) (h₂ : MeasurableSet t) :
    P ((fun ω => S (Z ω).2 ω) ⁻¹' s ∩ (fun ω => (Z ω).1) ⁻¹' t) =
      P (S 0 ⁻¹' s) * P ((fun ω => (Z ω).1) ⁻¹' t) := by
  let A (i : ℤ) := S i ⁻¹' s
  let B (i : ℤ) := {z : ℝ × ℤ | z.1 ∈ t ∧ z.2 = i}
  let L (i : ℤ) := Z ⁻¹' B i
  have hm (i : ℤ) : MeasurableSet (B i) :=
    (measurable_fst h₂).inter (measurable_snd (measurableSet_singleton i))
  have hd : Pairwise (Disjoint on L) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)
  have hd' : Pairwise (Disjoint on (fun i => A i ∩ L i)) :=
    fun _ _ h => (hd h).mono inter_subset_right inter_subset_right
  have he : (fun ω => S (Z ω).2 ω) ⁻¹' s ∩ (fun ω => (Z ω).1) ⁻¹' t = ⋃ i, A i ∩ L i := by
    ext ω
    simp [A,L,B]
  have he' : (fun ω => (Z ω).1) ⁻¹' t = ⋃ i, L i := by ext ω; simp [L,B]
  have hprod (i : ℤ) : P (A i ∩ L i) = P (S 0 ⁻¹' s) * P (L i) :=
    ((hi i).measure_inter_preimage_eq_mul _ _ h₁ (hm i)).trans
      (congrArg (· * P (L i)) ((hs i).measure_mem_eq h₁))
  have hn (i : ℤ) : NullMeasurableSet (L i) P := hz.nullMeasurableSet_preimage (hm i)
  rw [he,he',measure_iUnion₀ (fun _ _ h => (hd' h).aedisjoint)
    (fun i => ((hs i).aemeasurable_fst.nullMeasurableSet_preimage h₁).inter (hn i)),
    measure_iUnion₀ (fun _ _ h => (hd h).aedisjoint) hn,← ENNReal.tsum_mul_left]
  exact tsum_congr hprod

lemma flat_selected [IsProbabilityMeasure P] (hz : AEMeasurable Z P)
    (hs : ∀ i, IdentDistrib (S i) (S 0) P P) (hi : ∀ i, IndepFun (S i) Z P) :
    IdentDistrib (fun ω => S (Z ω).2 ω) (S 0) P P ∧
      IndepFun (fun ω => S (Z ω).2 ω) (fun ω => (Z ω).1) P := by
  have heval : Measurable (fun p : ℤ × (ℤ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  have hm : AEMeasurable (fun ω i => S i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hs i).aemeasurable_fst
  have hu : AEMeasurable (fun ω => S (Z ω).2 ω) P :=
    heval.comp_aemeasurable ((measurable_snd.comp_aemeasurable hz).prodMk hm)
  have hdist (s : Set ℝ) (h : MeasurableSet s) :
      P ((fun ω => S (Z ω).2 ω) ⁻¹' s) = P (S 0 ⁻¹' s) := by
    simpa using selected_inter hz hs hi h MeasurableSet.univ
  refine ⟨⟨hu,(hs 0).aemeasurable_snd,?_⟩,indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  · ext s h
    rw [Measure.map_apply_of_aemeasurable hu h,
      Measure.map_apply_of_aemeasurable (hs 0).aemeasurable_snd h,hdist s h]
  intro s t h₁ h₂
  rw [hdist s h₁]
  exact selected_inter hz hs hi h₁ h₂

lemma flat_join (h : LineInput.{v}) (hk : X.KernelInput) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ U V : Ω → ℝ, IdentDistrib U (X.score 0 p 0 0) X.law X.law ∧
      IdentDistrib V (X.score 0 r 0 0) X.law X.law ∧ IndepFun U V X.law ∧
      ∀ᵐ ω ∂X.law, U ω + V ω ≤ X.score 0 (p+r) 0 0 ω := by
  obtain ⟨hz,hi⟩ := X.joinPair_indep h le_rfl hp r 0
  obtain ⟨hu,hv⟩ := flat_selected (S := X.score 0 p 0) hz (X.score_law h 0 p 0) hi
  refine ⟨_,_,hu,X.score_law h (0+p) r 0 0,hv,?_⟩
  filter_upwards [hk.1] with ω hω
  exact (joinPair_wins hω.1 hω.2 (0+p) r 0).prepend hω.1 hω.2 le_rfl hp hr

end TetrominoDeposition.Ages.Diagram
