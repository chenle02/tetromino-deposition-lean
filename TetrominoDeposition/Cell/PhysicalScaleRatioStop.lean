/-
Le Chen. Backward stop events from L candidate groups, their measurability, disjointness, and
independence from prefix events before the group start. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioPrefix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma measurableSet_biUnion_nat {Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ℕ} {E : ℕ → Set Ω} (h : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i).union ih

def StopEv {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K L i : ℕ) : Set Ω :=
  groupGoodEv N M vr B δ η A Mp eps k t u K i ∩
    ⋂ j ∈ (Finset.range L).filter (fun j => i < j),
      (groupGoodEv N M vr B δ η A Mp eps k t u K j)ᶜ

lemma StopEv_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A Mp eps k : ℝ) (t u : Time) (K L i : ℕ) :
    MeasurableSet (StopEv N M vr B δ η A Mp eps k t u K L i) := by
  apply MeasurableSet.inter
  · exact groupGoodEv_measurable (N := N) (M := M) vr B δ η A Mp eps k t u K hM i
  · apply measurableSet_biInter_nat
    intro j
    exact (groupGoodEv_measurable (N := N) (M := M) vr B δ η A Mp eps k t u K hM j).compl

lemma StopEv_pairwise_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K L : ℕ) :
    PairwiseDisjoint (↑(Finset.range L) : Set ℕ) (StopEv N M vr B δ η A Mp eps k t u K L) := by
  intro i hi j hj hij
  change Disjoint (StopEv N M vr B δ η A Mp eps k t u K L i)
    (StopEv N M vr B δ η A Mp eps k t u K L j)
  apply Set.disjoint_left.mpr
  intro ω hωi hωj
  rw [StopEv] at hωi
  rw [StopEv] at hωj
  have hgi : ω ∈ groupGoodEv N M vr B δ η A Mp eps k t u K i := hωi.1
  have hgj : ω ∈ groupGoodEv N M vr B δ η A Mp eps k t u K j := hωj.1
  have hi_later : ω ∈ ⋂ m ∈ (Finset.range L).filter (fun m => i < m),
      (groupGoodEv N M vr B δ η A Mp eps k t u K m)ᶜ := hωi.2
  have hj_later : ω ∈ ⋂ m ∈ (Finset.range L).filter (fun m => j < m),
      (groupGoodEv N M vr B δ η A Mp eps k t u K m)ᶜ := hωj.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hjmem : j ∈ (Finset.range L).filter (fun k => i < k) :=
      Finset.mem_filter.mpr ⟨hj, hlt⟩
    have hnot := Set.mem_iInter.mp (Set.mem_iInter.mp hi_later j) hjmem
    exact hnot hgj
  · have himem : i ∈ (Finset.range L).filter (fun k => j < k) :=
      Finset.mem_filter.mpr ⟨hi, hgt⟩
    have hnot := Set.mem_iInter.mp (Set.mem_iInter.mp hj_later i) himem
    exact hnot hgi

lemma StopEv_resumeProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K L i : ℕ) :
    RecProx P (preResume N M (gridTime u t (i * K)))
      (StopEv N M vr B δ η A Mp eps k t u K L i) := by
  rw [StopEv]
  apply RecProx.inter
  · exact groupGoodEv_resumeProx hM vr B δ η A Mp eps k t u K i
      (gridTime u t (i * K)) 0 (by rw [add_zero])
  · apply RecProx.of_finset
    intro j hj
    have hmem := Finset.mem_filter.mp hj
    have hlt : i < j := hmem.2
    have hmul : i * K ≤ j * K := Nat.mul_le_mul_right K (le_of_lt hlt)
    have hnat : i * K + (j * K - i * K) = j * K := by omega
    let s_off : Time := gridTime 0 t (j * K - i * K)
    have hcs : gridTime u t (i * K) + s_off = gridTime u t (j * K) := by
      have hadd := gridTime_add u t (i * K) (j * K - i * K)
      rw [hnat] at hadd
      exact hadd.symm
    exact (groupGoodEv_resumeProx hM vr B δ η A Mp eps k t u K j
      (gridTime u t (i * K)) s_off hcs).compl

lemma prefixHeight_stoppedProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M)
    (vr Bsc Mp cp : ℝ) (h u_cut : Time) (hhu : h ≤ u_cut) :
    RecProx P (preStopped N M u_cut) (prefixHeightFlowSet N M vr Bsc Mp cp h) := by
  rw [prefixHeightFlowSet]
  apply RecProx.iInter
  intro y
  exact flow_mem_stoppedProx hM 0 h u_cut hhu (fun _ => 0) y (Set.Iic _) measurableSet_Iic

section StopBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma StopEv_prefix_inter_real_le [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (Bsc MpP cp : ℝ) (t u : Time) (K L i : ℕ) (_ht : 0 ≤ (t : ℝ))
    (hPFgood : 1 - (1 / 10 : ℝ) ≤ P.real (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))) :
    P.real (StopEv N M vr B δ η A Mp eps k t u K L i ∩
      (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))ᶜ) ≤
      (1 / 10 : ℝ) * P.real (StopEv N M vr B δ η A Mp eps k t u K L i) := by
  have hPFm : MeasurableSet (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K))) :=
    prefixHeightFlowSet_measurable hM _ _ _ _ _
  have hBadP : P.real ((prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))ᶜ) ≤
      (1 / 10 : ℝ) := by
    have hsum := measureReal_add_measureReal_compl (μ := P) hPFm
    have hu : P.real (Set.univ : Set Ω) = 1 := by simp
    rw [hu] at hsum
    linarith
  have hProxP : RecProx P (preStopped N M (gridTime u t (i * K)))
      ((prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))ᶜ) :=
    (prefixHeight_stoppedProx hM vr Bsc MpP cp (gridTime u t (i * K)) _ le_rfl).compl
  have hProxS := StopEv_resumeProx hM vr B δ η A Mp eps k t u K L i
  have hprod := measureReal_inter_of_cut_prox hM (gridTime u t (i * K)) hProxP hProxS
  rw [Set.inter_comm, hprod]
  have hSn : (0 : ℝ) ≤ P.real (StopEv N M vr B δ η A Mp eps k t u K L i) := measureReal_nonneg
  exact mul_le_mul_of_nonneg_right hBadP hSn

lemma stop_union_and_fail_bounds [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (Bsc MpP cp : ℝ) (t u : Time) (K L : ℕ) (ht : 0 ≤ (t : ℝ))
    (hno : P.real (⋂ i ∈ Finset.range L,
      (groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ) ≤ (1 / 10 : ℝ))
    (hPFgood : ∀ i : ℕ, i < L → 1 - (1 / 10 : ℝ) ≤
      P.real (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))) :
    (9 / 10 : ℝ) ≤ P.real (⋃ i ∈ Finset.range L, StopEv N M vr B δ η A Mp eps k t u K L i) ∧
    P.real (⋃ i ∈ Finset.range L, (StopEv N M vr B δ η A Mp eps k t u K L i ∩
      (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))ᶜ)) ≤ (1 / 10 : ℝ) := by
  classical
  let U : Set Ω := ⋃ i ∈ Finset.range L, StopEv N M vr B δ η A Mp eps k t u K L i
  let Fail : ℕ → Set Ω := fun i => StopEv N M vr B δ η A Mp eps k t u K L i ∩
    (prefixHeightFlowSet N M vr Bsc MpP cp (gridTime u t (i * K)))ᶜ
  let noG : Set Ω := ⋂ i ∈ Finset.range L,
    (groupGoodEv N M vr B δ η A Mp eps k t u K i)ᶜ
  have hUm : MeasurableSet U := measurableSet_biUnion_nat fun i =>
    StopEv_measurable hM vr B δ η A Mp eps k t u K L i
  have hStopMeas : ∀ i, MeasurableSet (StopEv N M vr B δ η A Mp eps k t u K L i) :=
    fun i => StopEv_measurable hM vr B δ η A Mp eps k t u K L i
  have hsubU : Uᶜ ⊆ noG := by
    intro ω hω
    have hωU : ω ∉ U := hω
    apply Set.mem_iInter.mpr
    intro j
    apply Set.mem_iInter.mpr
    intro hjL
    have hall : ∀ (n : ℕ) (j : ℕ), j < L → L - n ≤ j → ω ∉
        groupGoodEv N M vr B δ η A Mp eps k t u K j := by
      intro n
      induction n with
      | zero =>
        intro j hj hLj
        omega
      | succ n ih =>
        intro j hj hLj hGj
        apply hωU
        apply Set.mem_iUnion.mpr
        refine ⟨j, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_range.mpr hj
        · rw [StopEv]
          refine ⟨hGj, ?_⟩
          apply Set.mem_iInter.mpr
          intro m
          apply Set.mem_iInter.mpr
          intro hm
          have hjm : j < m := (Finset.mem_filter.mp hm).2
          have hmL : m < L := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          exact ih m hmL (by omega)
    have hkL : j < L := Finset.mem_range.mp hjL
    exact hall L j hkL (by omega)
  have hUc : P.real Uᶜ ≤ (1 / 10 : ℝ) := (measureReal_mono hsubU).trans hno
  have hsumU := measureReal_add_measureReal_compl (μ := P) hUm
  have hu1 : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [hu1] at hsumU
  constructor
  · change (9 / 10 : ℝ) ≤ P.real U
    linarith
  · have hsumFail := measureReal_biUnion_finset_le (μ := P) (Finset.range L) Fail
    have hsumP : ∀ i ∈ Finset.range L, P.real (Fail i) ≤ (1 / 10 : ℝ) * P.real (StopEv N M vr B δ η A Mp eps k t u K L i) := by
      intro i hi
      exact StopEv_prefix_inter_real_le hM vr B δ η A Mp eps k Bsc MpP cp t u K L i ht (hPFgood i (Finset.mem_range.mp hi))
    have hstep1 := Finset.sum_le_sum hsumP
    have hsumEq : ∑ i ∈ Finset.range L, P.real (StopEv N M vr B δ η A Mp eps k t u K L i) =
        P.real (⋃ i ∈ Finset.range L, StopEv N M vr B δ η A Mp eps k t u K L i) := by
      have hd' : PairwiseDisjoint (↑(Finset.range L) : Set ℕ)
          (StopEv N M vr B δ η A Mp eps k t u K L) :=
        StopEv_pairwise_disjoint (Ω := Ω) (N := N) (M := M) vr B δ η A Mp eps k t u K L
      exact (measureReal_biUnion_finset (α := Ω) (μ := P) hd' (fun b hb => hStopMeas b)).symm
    have hUle1 : P.real U ≤ 1 := probReal_le_one U
    change P.real (⋃ i ∈ Finset.range L, Fail i) ≤ (1 / 10 : ℝ)
    calc
      P.real (⋃ i ∈ Finset.range L, Fail i) ≤ ∑ i ∈ Finset.range L, P.real (Fail i) := hsumFail
      _ ≤ ∑ i ∈ Finset.range L, (1 / 10 : ℝ) * P.real (StopEv N M vr B δ η A Mp eps k t u K L i) := hstep1
      _ = (1 / 10 : ℝ) * P.real U := by rw [← Finset.mul_sum, hsumEq]
      _ ≤ (1 / 10 : ℝ) := by nlinarith

end StopBounds

end PhysicalScaleRatio

end TetrominoDeposition.Cell
