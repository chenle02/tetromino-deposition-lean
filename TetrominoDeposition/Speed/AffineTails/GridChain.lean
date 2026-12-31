/-
Le Chen. Unit (iii) AffineTails: chain probability bound for `fstopB` with
candidate sets given by a finite grid `Grid` cut off at the window right end,
restricted to horizon-safe window ends so `one_stop_max_ratioB` applies. For
every prescribed box-index list `l` the chain probability is at most
`((2 * C_b + C_N)/M)^l.length` with `κ, C_b, C_thr` fixed before the model.
-/
module

public import TetrominoDeposition.Speed.AffineTails.StopB

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

/-- Candidates from finite grid `Grid` that are `≤ t'`, allowed only for
horizon-safe right ends `t'`. -/
def candOn (T : ℝ) (κ : ℕ) (L : ℕ) (Grid : Finset Time) (t' : Time) : Finset Time := by
  classical
  exact if (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T ∧ (t' : ℝ) ≤ T then
    Grid.filter (fun q => q ≤ t')
  else ∅

lemma mem_candOn_le {T : ℝ} {κ L : ℕ} {Grid : Finset Time} {t' q : Time}
    (hq : q ∈ candOn T κ L Grid t') : q ≤ t' := by
  unfold candOn at hq
  split at hq
  · exact (Finset.mem_filter.mp hq).2
  · simp at hq

lemma mem_candOn_grid {T : ℝ} {κ L : ℕ} {Grid : Finset Time} {t' q : Time}
    (hq : q ∈ candOn T κ L Grid t') : q ∈ Grid := by
  unfold candOn at hq
  split at hq
  · exact (Finset.mem_filter.mp hq).1
  · simp at hq

lemma candOn_empty_of_not_hor {T : ℝ} {κ L : ℕ} {Grid : Finset Time} {t' : Time}
    (h : ¬ ((t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T ∧ (t' : ℝ) ≤ T)) :
    candOn T κ L Grid t' = ∅ := by
  unfold candOn
  rw [ite_eq_right h]

lemma candOn_eq_filter {T : ℝ} {κ L : ℕ} {Grid : Finset Time} {t' : Time}
    (h : (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T ∧ (t' : ℝ) ≤ T) :
    candOn T κ L Grid t' = Grid.filter (fun q => q ≤ t') := by
  unfold candOn
  rw [ite_eq_left h]

/-- Finite-grid chain probability bound for `fstopB` with `candOn`. -/
lemma gridChainB_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (Grid : Finset Time) (t : Time) (l : List ℤ),
          P.real (chainSet (candOn T κ L Grid)
            (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid)) t l) ≤
            ((2 * C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_max_ratioB.{v} hα C_N hC_N u ν h hfrac_pos
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel M T D L
    hM1 hT hD hD_eq hL hLub hLnat Grid t l
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (2 * C_b + C_N) / M := by positivity
  apply chainSet_real_le P (candOn T κ L Grid)
    (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid))
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopB_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i c
  · intro t' i c hc
    exact fstopB_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid)
      (fun c hc => mem_candOn_le (hq := hc)) hc i
  · intro t' i c hc
    exact fstopB_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid)
      (fun c hc => mem_candOn_le (hq := hc)) hc i
  · intro t' i
    exact fstopB_disj (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i
  · intro t' c hc A hA
    exact pastScoreMs_mono (N := N) (B := B) (read := read) (mem_candOn_le (hq := hc)) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (N := N) (B := B) hread_eq hM c hA hB
  · intro t' i
    by_cases hcond : (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T ∧ (t' : ℝ) ≤ T
    · exact hone_all S P N B hM hd read hread hread_eq hvel (candOn T κ L Grid) t' i
        hM1 hT hD hD_eq hL hLub hLnat (fun c hc => mem_candOn_le (hq := hc)) hcond.2 hcond.1
    · rw [candOn_empty_of_not_hor hcond]
      simpa using hp

end AffineTails
end TetrominoDeposition.Speed
