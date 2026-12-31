/-
Le Chen. Proof of the `LTRestartProp` statement (`LTRestart.lean` is untouched). Order integer
indices via a surjection from `ℕ`, disjoint the sets `A ∩ R (f n)` on the future side at cut
`t`, and multiply their real probabilities with `L (f n)` on the past side using
`fut_left_real_mul`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTRestart
public import TetrominoDeposition.Speed.AffineTails.ChainTrace
public import TetrominoDeposition.Speed.AffineTails.Bridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

section RestartAux

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

lemma readField_ae_scores
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) :
    readField read N B =ᵐ[P] readField readScores N B := by
  filter_upwards [search_event (cell_inputs hM).1] with ω hω
  exact (hread_eq (N ω) hω.1 hω.2 (marks (B ω))).trans
    (scores_eq hω.1 hω.2 (marks (B ω))).symm

lemma nullMeas_fut_of_mem {t : Time} (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) {A : Set S}
    (hA : MeasurableSet[futScoreMs (N := N) (B := B) read t] A) :
    NullMeasurableSet A P := by
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨s, hs, hpre⟩
  have hg0 : Measurable (fun ω => laterScores t (readField readScores N B ω)) :=
    (later_meas t).comp (sfield_meas scores_meas hM)
  refine ⟨(fun ω => laterScores t (readField readScores N B ω)) ⁻¹' s, hs.preimage hg0, ?_⟩
  have hae := readField_ae_scores hread_eq hM
  filter_upwards [hae] with ω hω
  have h1 : (ω ∈ (fun ω => laterScores t (readField read N B ω)) ⁻¹' s) ↔ (ω ∈ A) :=
    Set.ext_iff.mp hpre ω
  change (ω ∈ A) ↔ (laterScores t (readField readScores N B ω) ∈ s)
  rw [← h1]
  change (laterScores t (readField read N B ω) ∈ s) ↔ (laterScores t (readField readScores N B ω) ∈ s)
  rw [hω]

lemma nullMeas_past_of_mem {t : Time} (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) {A : Set S}
    (hA : MeasurableSet[pastScoreMs (N := N) (B := B) read t] A) :
    NullMeasurableSet A P := by
  rcases (MeasurableSpace.measurableSet_comap).mp hA with ⟨s, hs, hpre⟩
  have hg0 : Measurable (fun ω => earlierScores t (readField readScores N B ω)) :=
    (earlier_meas t).comp (sfield_meas scores_meas hM)
  refine ⟨(fun ω => earlierScores t (readField readScores N B ω)) ⁻¹' s, hs.preimage hg0, ?_⟩
  have hae := readField_ae_scores hread_eq hM
  filter_upwards [hae] with ω hω
  have h1 : (ω ∈ (fun ω => earlierScores t (readField read N B ω)) ⁻¹' s) ↔ (ω ∈ A) :=
    Set.ext_iff.mp hpre ω
  change (ω ∈ A) ↔ (earlierScores t (readField readScores N B ω) ∈ s)
  rw [← h1]
  change (earlierScores t (readField read N B ω) ∈ s) ↔ (earlierScores t (readField readScores N B ω) ∈ s)
  rw [hω]

lemma real_partition_aux {ι : Type*} [Countable ι] {A : ι → Set S}
    (hd : Pairwise (Function.onFun Disjoint A)) (hm : ∀ i, NullMeasurableSet (A i) P) :
    HasSum (fun i => P.real (A i)) (P.real (⋃ i, A i)) := by
  have he := measure_iUnion₀ (fun i j h => (hd h).aedisjoint) hm
  have ht : ∑' i, P (A i) ≠ ⊤ := he ▸ measure_ne_top P _
  have hs := ENNReal.summable_toReal ht
  unfold Measure.real
  rw [he, ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  exact hs.hasSum

lemma real_cover_aux {ι : Type*} [Countable ι] {A : ι → Set S} {D : Set S}
    {b : ι → ℝ} {B : ℝ}
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ∃ i, ω ∈ A i)
    (ha : ∀ i, P.real (A i) ≤ b i) (hb : HasSum b B) : P.real D ≤ B := by
  have hs := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ha hb.summable
  have he : ∑' i, P (A i) ≠ ⊤ := by
    have h := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
    simp only [ofReal_measureReal (measure_ne_top P _)] at h
    rw [← h]
    exact ENNReal.ofReal_ne_top
  refine le_trans (b := ∑' i, P.real (A i)) ?_ ((hs.tsum_le_tsum ha hb.summable).trans hb.tsum_eq.le)
  unfold Measure.real
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  refine ENNReal.toReal_mono he (le_trans (measure_mono_ae ?_) (measure_iUnion_le A))
  filter_upwards [hd] with ω h hω
  exact mem_iUnion.mpr (h hω)

end RestartAux

theorem restartPickedPrefix : LTRestartProp := by
  intro α S _instMS P _instP N B read hread_eq hM t A D R L ε ha hr hl hc hd hp
  have hε0 : (0 : ℝ) ≤ ε := le_trans measureReal_nonneg (hp 0)
  obtain ⟨f, hf⟩ := exists_surjective_nat ℤ
  set fam : ℕ → Set S := fun n => A ∩ R (f n) with hfam_def
  have hfam_meas : ∀ n, MeasurableSet[futScoreMs (N := N) (B := B) read t] (fam n) :=
    fun n => ha.inter (hr (f n))
  set T : ℕ → Set S := disjointed fam with hT_def
  have hT_meas : ∀ n, MeasurableSet[futScoreMs (N := N) (B := B) read t] (T n) := by
    intro n
    rw [hT_def, disjointed_eq_inter_compl]
    apply (hfam_meas n).inter
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact (hfam_meas j).compl
  have he : (⋃ n, T n) =ᵐ[P] A := by
    have heq : (⋃ n, T n) = ⋃ i : ℤ, (A ∩ R i) := by
      rw [hT_def, iUnion_disjointed]
      ext ω
      simp only [Set.mem_iUnion, hfam_def, Set.mem_inter_iff]
      constructor
      · rintro ⟨n, hA, hi⟩
        exact ⟨f n, hA, hi⟩
      · rintro ⟨i, hA, hi⟩
        obtain ⟨n, hfn⟩ := hf i
        exact ⟨n, hA, by rw [hfn]; exact hi⟩
    filter_upwards [hc] with ω hω
    rw [Set.ext_iff.mp heq ω]
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨i, hA, -⟩
      exact hA
    · intro hA
      obtain ⟨i, hi⟩ := hω hA
      exact ⟨i, hA, hi⟩
  have hs := real_partition_aux (P := P) (A := T)
    (by rw [hT_def]; exact disjoint_disjointed fam)
    (fun n => nullMeas_fut_of_mem hread_eq hM (hT_meas n))
  have he' : P.real (⋃ n, T n) = P.real A := congrArg ENNReal.toReal (measure_congr he)
  rw [he'] at hs
  refine real_cover_aux (A := fun n => T n ∩ L (f n)) ?_ ?_ (hs.mul_left ε)
  · filter_upwards [hc, hd] with ω hcω hdω hAD
    have hA : ω ∈ A := hAD.1
    have hU : ω ∈ ⋃ n, fam n := by
      obtain ⟨i, hi⟩ := hcω hA
      obtain ⟨n, hfn⟩ := hf i
      apply Set.mem_iUnion.mpr
      refine ⟨n, ?_⟩
      rw [hfam_def]
      exact ⟨hA, by rw [hfn]; exact hi⟩
    have hUT : ω ∈ ⋃ n, T n := by
      rw [hT_def, iUnion_disjointed]
      exact hU
    obtain ⟨n, hTn⟩ := Set.mem_iUnion.mp hUT
    have hsub : T n ⊆ fam n := by rw [hT_def]; exact disjointed_subset fam n
    have hfam_n : ω ∈ fam n := hsub hTn
    rw [hfam_def] at hfam_n
    have hRi : ω ∈ R (f n) := hfam_n.2
    have hLi : ω ∈ L (f n) := hdω hA hAD.2 (f n) hRi
    exact ⟨n, hTn, hLi⟩
  · intro n
    rw [fut_left_real_mul hread_eq hM t (hT_meas n) (hl (f n)), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hp (f n)) measureReal_nonneg

end AffineTails
end TetrominoDeposition.Speed
