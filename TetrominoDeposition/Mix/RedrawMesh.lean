/-
Le Chen. Proof of L:mix-redraw, fifth part: the maximal bound along a
path that is chosen by the clocks, first on a grid and then on refining grids. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.RedrawGrid
public import TetrominoDeposition.Mix.RedrawMax

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical

variable {A B v : Time}

/-- The grid of 2^m cells from B down to A, constant after its last age. -/
def halves (A B : Time) (m i : ℕ) : Time := B - ((min i (2^m) : ℕ) : ℝ≥0) / 2^m * (B - A)

lemma grid_coe (hAB : A ≤ B) (m i : ℕ) :
    (halves A B m i : ℝ) = B - ((min i (2^m) : ℕ) : ℝ) / 2^m * (B - A) := by
  have h1 : ((min i (2^m) : ℕ) : ℝ≥0) / 2^m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast min_le_right i (2^m)
  have h2 : ((min i (2^m) : ℕ) : ℝ≥0) / 2^m * (B - A) ≤ B :=
    (mul_le_of_le_one_left' h1).trans tsub_le_self
  rw [halves, NNReal.coe_sub h2, NNReal.coe_mul, NNReal.coe_sub hAB]
  push_cast
  rfl

lemma grid_anti (A B : Time) (m : ℕ) : Antitone (halves A B m) := by
  intro i j hij
  refine tsub_le_tsub_left (mul_le_mul_left ?_ _) _
  gcongr

lemma grid_zero (A B : Time) (m : ℕ) : halves A B m 0 = B := by simp [halves]

lemma grid_last (hAB : A ≤ B) (m : ℕ) : halves A B m (2^m) = A := by
  apply NNReal.coe_injective
  rw [grid_coe hAB, min_self]
  push_cast
  rw [div_self (by positivity)]; ring

lemma grid_step (hAB : A ≤ B) (m i : ℕ) :
    (halves A B m i : ℝ) - halves A B m (i+1) ≤ ((B : ℝ) - A) / 2^m := by
  have h0 : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr hAB
  have h1 : ((min (i+1) (2^m) : ℕ) : ℝ) ≤ (min i (2^m) : ℕ) + 1 := by exact_mod_cast (by omega)
  have h2 : (0 : ℝ) < 2^m := by positivity
  rw [grid_coe hAB, grid_coe hAB]
  calc _ = (((min (i+1) (2^m) : ℕ) : ℝ) - (min i (2^m) : ℕ)) * (((B : ℝ) - A) / 2^m) := by
        field_simp; ring
    _ ≤ 1 * (((B : ℝ) - A) / 2^m) := by gcongr; linarith
    _ = _ := one_mul _

/-- Some grid age is just after v. -/
lemma grid_near (hAB : A ≤ B) (m : ℕ) (hv : v ∈ Icc A B) :
    ∃ k ≤ 2^m, v ≤ halves A B m k ∧ (halves A B m k : ℝ) ≤ v + ((B : ℝ) - A) / 2^m := by
  have h0 : 0 ≤ ((B : ℝ) - A) / 2^m := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
  by_cases h : ∃ k, halves A B m k < v
  · classical
    have h1 := Nat.find_spec h
    have h2 : Nat.find h ≠ 0 := fun h3 => by
      rw [h3, grid_zero] at h1; exact h1.not_ge hv.2
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
    have h3 : v ≤ halves A B m k := not_lt.mp (Nat.find_min h (by omega))
    rw [hk] at h1
    refine ⟨k, ?_, h3, ?_⟩
    · by_contra h4
      have := (grid_anti A B m) (show 2^m ≤ k by omega)
      rw [grid_last hAB] at this
      have h5 : halves A B m (k+1) = halves A B m k := by
        simp only [halves]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact (h5 ▸ h1).not_ge h3
    · have := grid_step hAB m k
      have : (halves A B m (k+1) : ℝ) < v := NNReal.coe_lt_coe.mpr h1
      linarith
  · push Not at h
    refine ⟨2^m, le_rfl, h _, ?_⟩
    rw [grid_last hAB]
    have : (A : ℝ) ≤ v := NNReal.coe_le_coe.mpr hv.1
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise}

/-- On one grid. The clocks choose the number K of steps at each grid age. -/
theorem grid_prob (h : StickyNoise P N W) {g : ℕ → Time} (hg : Antitone g) {F : Set Counts}
    (mF : MeasurableSet F) {K : Counts → ℕ → ℕ} (mK : ∀ i, Measurable fun n => K n i)
    (f : ℕ → ℤ) (c : ℝ) (M : ℕ) :
    P {ω | N ω ∈ F ∧ ∃ j ≤ M, c ≤ |∑ i ∈ Finset.range j,
        cellTerm g (K (N ω)) (fun i => f (K (N ω) i)) (W ω) i|} ≤
      P (N ⁻¹' F) * ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((g 0 : ℝ) - g M) - c)) := by
  let z : Counts → Fin (M+1) → ℕ := fun n i => K n i
  have mz : Measurable z := Measurable.of_eval fun i => mK i
  let ext : (Fin (M+1) → ℕ) → ℕ → ℕ := fun ζ i => ζ ⟨min i M, by omega⟩
  let p : (Fin (M+1) → ℕ) → ℕ → Option ℤ := fun ζ i =>
    if ext ζ i = ext ζ (i+1) then some (f (ext ζ i)) else none
  let Q : (Fin (M+1) → ℕ) → Set Noise := fun ζ =>
    {w | ∃ j ≤ M, c ≤ |∑ i ∈ Finset.range j, gridTerm g (p ζ) w i|}
  have mQ (ζ) : MeasurableSet (Q ζ) := by
    have hm (i : ℕ) : Measurable fun w : Noise => gridTerm g (p ζ) w i := by
      unfold gridTerm
      cases p ζ i with
      | none => exact measurable_const
      | some z =>
        have hz (t : Time) : Measurable fun w : Noise => w z t :=
          (measurable_pi_apply t).comp (measurable_pi_apply z)
        exact (hz _).sub (hz _)
    simp only [Q, ofPred_exists, ← exists_prop]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun i _ => hm i))
  let S : (Fin (M+1) → ℕ) → Set Counts := fun ζ => F ∩ z ⁻¹' {ζ}
  have mS (ζ) : MeasurableSet (S ζ) := mF.inter (mz (measurableSet_singleton ζ))
  have hsub : {ω | N ω ∈ F ∧ ∃ j ≤ M, c ≤ |∑ i ∈ Finset.range j,
        cellTerm g (K (N ω)) (fun i => f (K (N ω) i)) (W ω) i|} ⊆
      ⋃ ζ, N ⁻¹' S ζ ∩ W ⁻¹' Q ζ := by
    rintro ω ⟨hF, j, hj, hc⟩
    refine mem_iUnion.mpr ⟨z (N ω), ⟨hF, rfl⟩, j, hj, hc.trans_eq ?_⟩
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have e1 : ext (z (N ω)) i = K (N ω) i := by simp only [ext, z]; rw [min_eq_left (by omega)]
    have e2 : ext (z (N ω)) (i+1) = K (N ω) (i+1) := by
      simp only [ext, z]; rw [min_eq_left (by omega)]
    simp only [cellTerm, gridTerm, p, e1, e2]
    split_ifs <;> rfl
  have hdis : Pairwise (Disjoint on fun ζ => N ⁻¹' S ζ) := by
    intro ζ ζ' hne
    exact disjoint_left.mpr fun ω h1 h2 => hne (h1.2.symm.trans h2.2)
  have hN : Measurable N := h.clocks.1
  calc _ ≤ ∑' ζ, P (N ⁻¹' S ζ ∩ W ⁻¹' Q ζ) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' ζ, P (N ⁻¹' S ζ) *
        ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((g 0 : ℝ) - g M) - c)) := by
      refine tsum_le_tsum fun ζ => ?_
      rw [h.indep.measure_inter_preimage_eq_mul _ _ (mS ζ) (mQ ζ)]
      exact mul_le_mul_right (grid_max h hg (p ζ) c M) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hdis fun ζ => hN (mS ζ)]
      exact mul_le_mul_left (measure_mono (iUnion_subset fun ζ => preimage_mono inter_subset_left)) _

/-- On refining grids: the same bound for the event that all fine grids see the level. -/
theorem mesh_prob (h : StickyNoise P N W) (hAB : A ≤ B) {F : Set Counts}
    (mF : MeasurableSet F) {K : Counts → Time → ℕ} (mK : ∀ s, Measurable fun n => K n s)
    (f : ℕ → ℤ) (c : ℝ) :
    P {ω | N ω ∈ F ∧ ∀ᶠ m in atTop, ∃ j ≤ 2^m, c ≤ |∑ i ∈ Finset.range j,
        cellTerm (halves A B m) (fun i => K (N ω) (halves A B m i))
          (fun i => f (K (N ω) (halves A B m i))) (W ω) i|} ≤
      P (N ⁻¹' F) * ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((B : ℝ) - A) - c)) := by
  let E : ℕ → Set Ω := fun m => {ω | N ω ∈ F ∧ ∃ j ≤ 2^m, c ≤ |∑ i ∈ Finset.range j,
        cellTerm (halves A B m) (fun i => K (N ω) (halves A B m i))
          (fun i => f (K (N ω) (halves A B m i))) (W ω) i|}
  have hE (m) : P (E m) ≤ P (N ⁻¹' F) *
      ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((B : ℝ) - A) - c)) := by
    have := grid_prob h (grid_anti A B m) mF (K := fun n i => K n (halves A B m i))
      (fun i => mK _) f c (2^m)
    rwa [grid_zero, grid_last hAB] at this
  let U : ℕ → Set Ω := fun l => ⋂ m ≥ l, E m
  have hU : Monotone U := fun l l' hl ω hω =>
    mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hω m (hl.trans hm)
  have hsub : {ω | N ω ∈ F ∧ ∀ᶠ m in atTop, ∃ j ≤ 2^m, c ≤ |∑ i ∈ Finset.range j,
        cellTerm (halves A B m) (fun i => K (N ω) (halves A B m i))
          (fun i => f (K (N ω) (halves A B m i))) (W ω) i|} ⊆ ⋃ l, U l := by
    rintro ω ⟨hF, hm⟩
    obtain ⟨l, hl⟩ := eventually_atTop.mp hm
    exact mem_iUnion.mpr ⟨l, mem_iInter₂.mpr fun m hm => ⟨hF, hl m hm⟩⟩
  refine (measure_mono hsub).trans ?_
  rw [hU.measure_iUnion]
  exact iSup_le fun l => (measure_mono (iInter₂_subset l le_rfl)).trans (hE l)

/-- A path with noise above the level is seen by all fine grids. -/
theorem mesh_sees {n : Counts} {w : Noise} {d : List ℤ} {x y : ℤ} {q c : ℝ}
    (hw : ∀ i, IsCadlag (w i)) (hAB : A ≤ B) (hv : v ∈ Icc A B)
    (h : NoiseRoute 0 n w v true B x d y q) (hq : c < |q|) {K : Time → ℕ} {f : ℕ → ℤ}
    (ht : ∀ (g : ℕ → Time) (i : ℕ), v ≤ g i →
      tracks n w true B x d g (fun i => K (g i)) (fun i => f (K (g i))) 0 i) :
    ∀ᶠ m in atTop, ∃ j ≤ 2^m, c ≤ |∑ i ∈ Finset.range j,
      cellTerm (halves A B m) (fun i => K (halves A B m i)) (fun i => f (K (halves A B m i))) w i| := by
  obtain ⟨δ, hδ, hl⟩ := grid_limit hw h (|q| - c) (sub_pos.mpr hq)
  have hlim : Tendsto (fun m : ℕ => ((B : ℝ) - A) / 2^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [hlim.eventually (ge_mem_nhds hδ)] with m hm
  obtain ⟨k, hk, h1, h2⟩ := grid_near hAB m hv
  refine ⟨k, hk, ?_⟩
  have := hl (halves A B m) (fun i => K (halves A B m i)) (fun i => f (K (halves A B m i))) 0 k 0
    (grid_anti A B m) k.zero_le (fun i => (grid_step hAB m i).trans hm) h1 (h2.trans (by linarith))
    (grid_zero A B m) fun i _ hi => ht _ i (h1.trans (grid_anti A B m hi))
  rw [Nat.Ico_zero_eq_range] at this
  have h3 := abs_sub_abs_le_abs_sub q (∑ i ∈ Finset.range k, cellTerm (halves A B m)
    (fun i => K (halves A B m i)) (fun i => f (K (halves A B m i))) w i)
  rw [abs_sub_comm] at h3
  linarith

end TetrominoDeposition.Mix
