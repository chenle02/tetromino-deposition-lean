/-
Le Chen. T:ring-sign, from the choice of the winner in L:jar-cut. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Quiet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- With interaction the speeds increase strictly with the width. -/
theorem site_strict (hc : CutChoice) {L L' : ℕ} (ha : Admissible L μ) (h : L < L') {g : Mark}
    (hg : Cell.interacting g) (hm : μ {g} ≠ 0) : siteSpeed L μ < siteSpeed L' μ := by
  have step (M : ℕ) (hM : L ≤ M) : siteSpeed M μ < siteSpeed (M+1) μ := by
    have : NeZero M := ⟨by have := ha.1; omega⟩
    exact speed_step hc (wider ha hM) (wider ha (by omega)) hg hm
  induction L', (show L+1 ≤ L' from h) using Nat.le_induction with
  | base => exact step L le_rfl
  | succ M hM ih => exact (ih hM).trans (step M (by omega))

/-- **T:ring-sign**, given the choice of the winner in L:jar-cut. -/
theorem sign_of_cut.{u} (hc : CutChoice) : RingSignTarget.{u} := by
  intro μ _
  obtain ⟨S, _, P, _, N, B, h⟩ := inputs_exist.{u} μ
  obtain ⟨H, hH⟩ := flat_exists h
  refine ⟨Cell.lineSpeed P N B .output 0, fun L => siteSpeed L μ, line_rate h hH,
    fun L _ ha => site_rate ha, fun L L' ha hL => ⟨fun hi => ?_, fun hq => ?_⟩⟩
  · obtain ⟨g, hg, hm⟩ : ∃ g, Cell.interacting g ∧ μ {g} ≠ 0 := by
      by_contra! hn
      refine hi.ne' ?_
      rw [← biUnion_of_singleton {g | Cell.interacting g}]
      exact (measure_biUnion_null_iff (to_countable _)).mpr hn
    have : NeZero (L'+1) := inferInstance
    exact ⟨site_strict hc ha hL hg hm, (site_strict hc (wider ha hL.le) L'.lt_succ_self hg hm).trans_le
      (site_le_line hc (wider ha (by omega)) h hH)⟩
  · have n₁ : NeZero L := ⟨by have := ha.1; omega⟩
    have n₂ : NeZero L' := ⟨by omega⟩
    have e₁ := quiet_speed ha hq
    have e₂ := quiet_speed (wider ha hL.le) hq
    have e₃ := quiet_line h hH hq
    exact ⟨e₁.trans e₂.symm, e₂.trans e₃.symm, e₃⟩

end TetrominoDeposition.Ring.Sign
