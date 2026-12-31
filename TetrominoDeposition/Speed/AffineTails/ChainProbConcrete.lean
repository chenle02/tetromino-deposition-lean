/-
Le Chen. Unit (iii) AffineTails: concrete finite-grid chain probability bound
for `fstop` from `chainSet_real_le` and `one_stop_ratio`. For every prescribed
list `l` of box indices the chain probability is at most `((C_b + C_N)/M)^l.length`
with `κ, C_b, C_thr` fixed before the model, and no factor for grid size.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ChainProb
public import TetrominoDeposition.Speed.AffineTails.OneStop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma testSet_amb_meas {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {α : unitInterval} {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν θ R : ℝ) (L : ℕ) (c t : Time) (i : ℤ) :
    MeasurableSet (testSet P N B read u ν θ R L c t i) := by
  have h : ∀ y ∈ boxI L i, MeasurableSet {ω : S | R < wScoreR P N B read u ν θ y (wCT c t) ω} := by
    intro y _
    exact measurableSet_Ioi.preimage (wScoreR_meas hread hM u ν θ y (wCT c t))
  exact Finset.measurableSet_biUnion _ h

lemma testAny_amb_meas {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {α : unitInterval} {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν θ R : ℝ) (c t : Time) :
    MeasurableSet (testAny P N B read u ν θ R c t) := by
  have h : ∀ y : ℤ, MeasurableSet {ω : S | R < wScoreR P N B read u ν θ y (wCT c t) ω} :=
    fun y => measurableSet_Ioi.preimage (wScoreR_meas hread hM u ν θ y (wCT c t))
  exact MeasurableSet.iUnion h

lemma fstop_amb_meas {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {α : unitInterval} {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν θ R : ℝ) (L : ℕ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) :
    MeasurableSet (fstop P N B read u ν θ R L Cand t i c) := by
  apply MeasurableSet.inter (testSet_amb_meas hread hM u ν θ R L c t i)
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro c' _
  exact testAny_amb_meas hread hM u ν θ R c' t

/-- Chain probability `p^l.length` for `fstop` on a finite-grid candidate family. -/
lemma finiteGrid_chain_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h θ : ℝ) (hfrac_pos : 0 < h) (hθ : |θ| ≤ h) :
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
          P.real (chainSet Cand (fstop P N B read u ν θ ((C_thr + 1) * (L : ℝ)) L Cand) t l) ≤
            ((C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_ratio.{v} hα C_N hC_N u ν h θ hfrac_pos hθ
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel Grid Cand hCand_t hCand_le t l M T D L
    hM1 hT hD hD_eq hL hLub hLnat hGrid_le hGrid_hor
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (C_b + C_N) / M := by positivity
  apply chainSet_real_le P Cand (fstop P N B read u ν θ ((C_thr + 1) * (L : ℝ)) L Cand)
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstop_amb_meas hread hM u ν θ ((C_thr + 1) * (L : ℝ)) L Cand t' i c
  · intro t' i c hc
    exact fstop_past_meas (P := P) (N := N) (B := B) u ν θ ((C_thr + 1) * (L : ℝ)) L Cand
      (fun c hc => hCand_le t' c hc) hc i
  · intro t' i c hc
    exact fstop_fut_meas (P := P) (N := N) (B := B) u ν θ ((C_thr + 1) * (L : ℝ)) L Cand
      (fun c hc => hCand_le t' c hc) hc i
  · intro t' i
    exact fstop_disj (P := P) (N := N) (B := B) (read := read) u ν θ ((C_thr + 1) * (L : ℝ)) L Cand t' i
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
