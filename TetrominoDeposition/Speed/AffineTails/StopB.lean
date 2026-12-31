/-
Le Chen. Unit (iii) AffineTails: box-restricted stop family `fstopB` (the
first-passage condition above `c` uses `maxTestSet` on the same box `i` rather
than `maxTestAny` over all outputs), its measurability and disjointness, and
its one-stop and finite-grid chain probability bounds. Same probability bound
`(2 * C_b + C_N)/M` as for `fstopM`, with common `κ, C_b, C_thr` before models.
-/
module

public import TetrominoDeposition.Speed.AffineTails.MaxChainProb
public import TetrominoDeposition.Speed.AffineTails.MaxStopProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits}

def fstopB (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ)
    (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) : Set S :=
  maxTestSet P N B read u ν h R L i c t ∩
    (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestSet P N B read u ν h R L i c' t)ᶜ

lemma mem_fstopB {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    {Cand : Time → Finset Time} {t c : Time} {i : ℤ} {ω : S} :
    ω ∈ fstopB P N B read u ν h R L Cand t i c ↔
      ω ∈ maxTestSet P N B read u ν h R L i c t ∧
      ∀ c' ∈ Cand t, c < c' → ω ∉ maxTestSet P N B read u ν h R L i c' t := by
  simp only [fstopB, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
    not_exists]
  tauto

lemma fstopB_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time)
    {t : Time} (hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (fstopB P N B read u ν h R L Cand t i c) := by
  have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestSet P N B read u ν h R L i c t) :=
    maxTestSet_fut_meas u ν h R L hL (hCand c hc) i
  have hU : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestSet P N B read u ν h R L i c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' hc'
    have hlt : c < c' := (Finset.mem_filter.mp hc').2
    have hct' : c' ≤ t := hCand c' (Finset.mem_of_mem_filter c' hc')
    rw [maxTestSet_eq_biUnion hL]
    apply Finset.measurableSet_biUnion
    intro y hy
    apply Finset.measurableSet_biUnion
    intro θ hθ
    exact wScoreR_gt_right u ν θ y (le_min hlt.le (le_trans hlt.le hct')) R
  have h2 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestSet P N B read u ν h R L i c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopB_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time)
    {t : Time} (_hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (_hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (fstopB P N B read u ν h R L Cand t i c) := by
  have h1 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (maxTestSet P N B read u ν h R L i c t) :=
    maxTestSet_past_meas u ν h R L hL (le_refl t) i
  have hU : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestSet P N B read u ν h R L i c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' _
    rw [maxTestSet_eq_biUnion hL]
    apply Finset.measurableSet_biUnion
    intro y hy
    apply Finset.measurableSet_biUnion
    intro θ hθ
    apply wScoreR_gt_left u ν θ y (wCT c' t) _ R
    rw [wCT_end]
  have h2 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestSet P N B read u ν h R L i c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopB_disj {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (_hL : 1 ≤ L) (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    (↑(Cand t) : Set Time).PairwiseDisjoint (fstopB P N B read u ν h R L Cand t i) := by
  intro c1 hc1 c2 hc2 hne
  change Disjoint (fstopB P N B read u ν h R L Cand t i c1)
    (fstopB P N B read u ν h R L Cand t i c2)
  apply Set.disjoint_left.mpr
  intro ω hω1 hω2
  have h1 := (mem_fstopB (P := P) (read := read)).mp hω1
  have h2 := (mem_fstopB (P := P) (read := read)).mp hω2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h1.2 c2 hc2 hlt) h2.1
  · exact (h2.2 c1 hc1 hgt) h1.1

lemma fstopB_amb_meas {α : unitInterval}
    {read : Counts × Marks → ScoreField} (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) :
    MeasurableSet (fstopB P N B read u ν h R L Cand t i c) := by
  apply MeasurableSet.inter (maxTestSet_amb_meas hread hM u ν h R L hL i c t)
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro c' _
  exact maxTestSet_amb_meas hread hM u ν h R L hL i c' t

/-- Bad extension event at the random chosen `(y, θ)` and maximizing input. -/
lemma pairBadM_prob_leB {α : unitInterval} {read : Counts × Marks → ScoreField}
    (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hα : 0 < (α : ℝ)) (hM : MarkedClocks α P N B) (C_N h : ℝ) (hd : NearbySpec.{v} C_N)
    (hC_N : 0 < C_N) (hfrac_pos : 0 < h)
    (hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
      velocity P N (marks ∘ B) u + ν * θ')
    {T D : ℝ} (hT : 1 ≤ T) (hD_eq : D = horizonScale (affineMean P N B u) T)
    (L : ℕ) (R : ℝ) (Cand : Time → Finset Time) (i : ℤ) {c t : Time}
    (hc : c ∈ Cand t) (hCand_le : ∀ c ∈ Cand t, c ≤ t) (hL : 1 ≤ L) (hcT : (c : ℝ) ≤ T)
    {L₀ : ℝ} (hL₀pos : 0 < L₀) :
    P.real (fstopB P N B read u ν h R L Cand t i c ∩ pairBadM P N B read u ν L₀ h R L i c t) ≤
      P.real (fstopB P N B read u ν h R L Cand t i c) * ((C_N * D) / L₀) := by
  have hc_le : c ≤ t := hCand_le c hc
  have hDpos : 0 < D := by
    rw [hD_eq]
    exact lt_of_lt_of_le one_pos (horizonScale_ge_one hα hM u hT)
  have hCD : 0 ≤ (C_N * D) / L₀ := div_nonneg (mul_nonneg hC_N.le hDpos.le) hL₀pos.le
  have hFp : ∀ v : (ℤ × ↥(slopes2 h)) × ℤ,
      P.real (extFail P N B read u ν v.1.2.val L₀ c v.2) ≤ (C_N * D) / L₀ :=
    fun v => extFail_prob_le (P := P) (N := N) (B := B) (θ := v.1.2.val) hread_eq hα hM C_N h hd hC_N
      hfrac_pos (slopes2_abs_le hfrac_pos v.1.2.property) hvel hT hD_eq c hcT hL₀pos v.2
  unfold pairBadM
  exact prob_param_fibres_real_le (P := P) hread hread_eq hM
    (tripleX P N B read u ν h R L i c t)
    (fun v => tripleX_fiber_meas (P := P) (N := N) (B := B) (read := read) u ν h R L hc_le i v)
    (fstopB P N B read u ν h R L Cand t i c)
    (fstopB_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h R L hL Cand
      (fun c hc => hCand_le c hc) hc i)
    (fun v : (ℤ × ↥(slopes2 h)) × ℤ => extFail P N B read u ν v.1.2.val L₀ c v.2)
    (fun v => extFail_left_meas (P := P) (N := N) (B := B) (read := read) u ν v.1.2.val L₀ c v.2)
    hCD hFp

/-- One-stop bound for `fstopB` (two-slope `maxScore` on each box) with common
`κ, C_b, C_thr` before models. -/
lemma one_stop_max_ratioB {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        (Cand : Time → Finset Time) (t : Time) (i : ℤ)
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (_hCand_le : ∀ c ∈ Cand t, c ≤ t) (_htT : (t : ℝ) ≤ T)
        (_hhor : (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T),
          P.real (⋃ c ∈ Cand t, fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L Cand t i c) ≤
            (2 * C_b + C_N) / M := by
  have hθn : |-h| ≤ h := by rw [abs_neg, abs_of_pos hfrac_pos]
  have hθp : |h| ≤ h := (abs_of_pos hfrac_pos).le
  obtain ⟨KA, CbA, CthA, hKA, hCbA, hCthA, hboxA⟩ :=
    box_bound_ratio.{v} hα C_N hC_N u ν h (-h) hfrac_pos hθn
  obtain ⟨KB, CbB, CthB, hKB, hCbB, hCthB, hboxB⟩ :=
    box_bound_ratio.{v} hα C_N hC_N u ν h h hfrac_pos hθp
  refine ⟨max KA KB, (max CbA CbB), (max CthA CthB), ?_, ?_, ?_, ?_⟩
  · exact le_trans hKA (Nat.le_max_left _ _)
  · exact lt_of_lt_of_le hCbA (le_max_left _ _)
  · exact lt_of_lt_of_le hCthA (le_max_left _ _)
  · intro S _ P _ N B hM hd read hread hread_eq hvel Cand t i M T D L hM1 hT hD hD_eq hL hLub hLnat
      hCand_le htT hhor
    have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
    have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
    have hLpos : (0 : ℝ) < (L : ℝ) := by nlinarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := hLpos.le
    have hR_def : (((max CthA CthB) + 1) * (L : ℝ)) - (L : ℝ) = (max CthA CthB) * (L : ℝ) := by ring
    have hJcard : ((boxI L i).card : ℝ) ≤ (L : ℝ) + 1 := by
      rw [boxI_card hLnat]; linarith
    have hJdist : ∀ y ∈ boxI L i, |((y : ℝ) - ((i * (L : ℤ) : ℤ) : ℝ))| ≤ (L : ℝ) :=
      fun y hy => boxI_dist hLnat hy
    have hGθ_prob : ∀ θ ∈ slopes2 h,
        P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω} ≤ (max CbA CbB) / M := by
      intro θ hθmem
      rw [mem_slopes2] at hθmem
      rcases hθmem with hθ' | hθ'
      · subst θ
        have hhor1 : (t : ℝ) + (KA : ℝ) * (L : ℝ) ≤ 2 * T := by
          have hk : (KA : ℝ) ≤ ((max KA KB : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_left KA KB
          nlinarith [mul_le_mul_of_nonneg_right hk hL0]
        have h1 := hboxA S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hJcard hJdist hhor1
        have hsub : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} ⊆
            {ω : S | ∃ y ∈ boxI L i, CthA * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthA * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbA / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_left _ _
        have hbase : P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν (-h) y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν (-h) y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
          filter_upwards [search_event (cell_inputs hM).1] with ω hω
          apply exists_congr
          intro y
          apply and_congr_right
          intro _
          rw [wScoreR_eq_winAffineScore hread_eq u ν (-h) y (initialWindow t) ω hω.1 hω.2,
            winAffineScore_initialWindow]
        rw [measureReal_congr hae]
        exact hbase
      · subst θ
        have hhor2 : (t : ℝ) + (KB : ℝ) * (L : ℝ) ≤ 2 * T := by
          have hk : (KB : ℝ) ≤ ((max KA KB : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right KA KB
          nlinarith [mul_le_mul_of_nonneg_right hk hL0]
        have h1 := hboxB S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hJcard hJdist hhor2
        have hsub : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} ⊆
            {ω : S | ∃ y ∈ boxI L i, CthB * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthB * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbB / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_right _ _
        have hbase : P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν h y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν h y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          filter_upwards [search_event (cell_inputs hM).1] with ω hω
          apply exists_congr
          intro y
          apply and_congr_right
          intro _
          rw [wScoreR_eq_winAffineScore hread_eq u ν h y (initialWindow t) ω hω.1 hω.2,
            winAffineScore_initialWindow]
        rw [measureReal_congr hae]
        exact hbase
    set G : Set S := ⋃ θ ∈ slopes2 h, {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
      wScoreR P N B read u ν θ y (initialWindow t) ω} with hG_def
    have hG_prob : P.real G ≤ 2 * ((max CbA CbB) / M) := by
      rw [hG_def]
      have hsum := measureReal_biUnion_finset_le (μ := P) (slopes2 h)
        (fun θ : ℝ => {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω})
      have hcard : ((slopes2 h).card : ℝ) ≤ 2 := by
        have hc_nat : (slopes2 h).card ≤ 2 := by
          have h1 : (slopes2 h).card ≤ ({h} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          rw [Finset.card_singleton] at h1
          exact h1
        exact_mod_cast hc_nat
      have hsum_le : ∑ θ ∈ slopes2 h, P.real ({ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω}) ≤ ∑ θ ∈ slopes2 h, ((max CbA CbB) / M) :=
        Finset.sum_le_sum (fun θ hθ => hGθ_prob θ hθ)
      have hsum_const : (∑ θ ∈ slopes2 h, ((max CbA CbB) / M)) = ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hlast : ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) ≤ 2 * ((max CbA CbB) / M) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hsub : P.real (⋃ c ∈ Cand t, fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) ≤
        P.real (G ∪ ⋃ c ∈ Cand t, (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
          pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t)) := by
      apply real_le_of_ae_subset P
      filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨c, hc, hAc⟩ := hmem
      by_cases hE : ω ∈ pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t
      · apply Or.inr
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨c, hc, hAc, hE⟩
      · apply Or.inl
        have hct : c ≤ t := hCand_le c hc
        have hAc_pair := (mem_fstopB (P := P) (read := read)).mp hAc
        have hyP := pairPick_mem (P := P) (read := read) (u := u) (ν := ν) (h := h) (R := (((max CthA CthB) + 1) * (L : ℝ))) hLnat hAc_pair.1
        have hExt : -((L : ℝ)) ≤ wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) (xOf N B read u ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (wCT c t) ω) (initialWindow c) ω := by
          apply not_lt.mp
          simpa only [pairBadM, tripleX, extFail, Set.mem_ofPred_eq] using hE
        have hhyR : ((((max CthA CthB) + 1) * (L : ℝ))) < wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(c, t), hct⟩ : Window) ω := by
          rw [← wCT_eq hct]
          have h2 := hyP.2
          dsimp only [pairScore] at h2
          exact h2
        obtain ⟨q₁, hpass1, hval1⟩ := xOf_spec (P := P) (N := N) (B := B) hread_eq u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (wCT c t) ω hω.1 hω.2
        rw [wCT_eq hct] at hpass1 hval1 hExt
        dsimp only at hpass1 hval1 hExt
        rw [show initialWindow c = (⟨(0, c), bot_le⟩ : Window) from rfl] at hExt
        have hjoin := wScoreR_join_lower (P := P) (N := N) (B := B) hread_eq u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val)
          (t0 := (0 : Time)) (t1 := c) (t2 := t) (bot_le : (0 : Time) ≤ c) hct
          (x := (xOf N B read u ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(c, t), hct⟩ : Window) ω)) (y := ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1)) (q₁ := q₁) ω hω.1 hω.2 hpass1 hval1
        have hw_eq : wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(0, t), le_trans (bot_le : (0 : Time) ≤ c) hct⟩ : Window) ω =
            wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (initialWindow t) ω := rfl
        rw [hw_eq] at hjoin
        have hθmem : ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ∈ slopes2 h := (pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.property
        rw [hG_def]
        apply Set.mem_iUnion.mpr
        refine ⟨((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val), ?_⟩
        apply Set.mem_iUnion.mpr
        refine ⟨hθmem, ?_⟩
        refine ⟨((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1), hyP.1, ?_⟩
        linarith
    have hAc_meas : ∀ c ∈ Cand t, MeasurableSet (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) := by
      intro c hc
      have hF := fstopB_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h (((max CthA CthB) + 1) * (L : ℝ)) L hLnat Cand
        (fun c hc => hCand_le c hc) hc i
      exact futScoreMs_le read hread hM c hF
    have hV_le : P.real (⋃ c ∈ Cand t, (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
        pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t)) ≤ (C_N * D) / (L : ℝ) := by
      have hpF0 : (0 : ℝ) ≤ (C_N * D) / (L : ℝ) := by positivity
      calc P.real (⋃ c ∈ Cand t, (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
              pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t))
          ≤ ∑ c ∈ Cand t, P.real (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
              pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t) :=
            measureReal_biUnion_finset_le (μ := P) _ _
        _ ≤ ∑ c ∈ Cand t, (P.real (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) * ((C_N * D) / (L : ℝ))) := by
            apply Finset.sum_le_sum
            intro c hc
            have hc_le : c ≤ t := hCand_le c hc
            have hcc : (c : ℝ) ≤ T := by
              have h1 : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hc_le
              linarith
            exact pairBadM_prob_leB hread hread_eq hα hM C_N h hd hC_N hfrac_pos hvel hT hD_eq
              L (((max CthA CthB) + 1) * (L : ℝ)) Cand i hc hCand_le hLnat hcc hLpos
        _ = (∑ c ∈ Cand t, P.real (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c)) * ((C_N * D) / (L : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = P.real (⋃ c ∈ Cand t, fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) * ((C_N * D) / (L : ℝ)) := by
            rw [measureReal_biUnion_finset (μ := P) (fstopB_disj u ν h (((max CthA CthB) + 1) * (L : ℝ)) L hLnat Cand t i) hAc_meas]
        _ ≤ 1 * ((C_N * D) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ = (C_N * D) / (L : ℝ) := one_mul _
    have hCNL : (C_N * D) / (L : ℝ) ≤ C_N / M := by
      rw [div_le_div_iff₀ hLpos hMpos]
      have hm := mul_le_mul_of_nonneg_left hL hC_N.le
      nlinarith [hm]
    have h_union := measureReal_union_le (μ := P) G (⋃ c ∈ Cand t, (fstopB P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
      pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t))
    have hdiv2 : (2 * (max CbA CbB) + C_N) / M = 2 * ((max CbA CbB) / M) + C_N / M := by
      rw [add_div]
      ring
    rw [hdiv2]
    linarith

lemma finiteGrid_maxChainB_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        (Grid : Finset Time) (Cand : Time → Finset Time)
        (_hCand_t : ∀ t' c, c ∈ Cand t' → t' ∈ Grid)
        (_hCand_le : ∀ t' c, c ∈ Cand t' → c ≤ t')
        (t : Time) (l : List ℤ) {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (_hGrid_le : ∀ t' ∈ Grid, (t' : ℝ) ≤ T)
        (_hGrid_hor : ∀ t' ∈ Grid, (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T),
          P.real (chainSet Cand (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L Cand) t l) ≤
            ((2 * C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_max_ratioB.{v} hα C_N hC_N u ν h hfrac_pos
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel Grid Cand hCand_t hCand_le t l M T D L
    hM1 hT hD hD_eq hL hLub hLnat hGrid_le hGrid_hor
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (2 * C_b + C_N) / M := by positivity
  apply chainSet_real_le P Cand (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L Cand)
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopB_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) L hLnat Cand t' i c
  · intro t' i c hc
    exact fstopB_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat Cand (fun c hc => hCand_le t' c hc) hc i
  · intro t' i c hc
    exact fstopB_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat Cand (fun c hc => hCand_le t' c hc) hc i
  · intro t' i
    exact fstopB_disj (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat Cand t' i
  · intro t' c hc A hA
    exact pastScoreMs_mono (N := N) (B := B) (read := read) (hCand_le t' c hc) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (N := N) (B := B) hread_eq hM c hA hB
  · intro t' i
    by_cases ht' : t' ∈ Grid
    · exact hone_all S P N B hM hd read hread hread_eq hvel Cand t' i hM1 hT hD hD_eq hL hLub hLnat
        (fun c hc => hCand_le t' c hc) (hGrid_le t' ht') (hGrid_hor t' ht')
    · have hCempty : Cand t' = (∅ : Finset Time) := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨c, hc⟩
        exact ht' (hCand_t t' c hc)
      rw [hCempty]
      simpa using hp

end AffineTails
end TetrominoDeposition.Speed
