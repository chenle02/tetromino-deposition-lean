/-
Le Chen. Large matches above a common cutoff. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleAssembly.Target

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.ScaleAssembly

/-- A strict width cutoff excludes the entire initial interval, even
when B is constant near its right endpoint. -/
lemma select_matches (cm : ConditionalMatch) {B : ℝ → ℝ} {t₀ a R s ε : ℝ}
    (hr : Box.firstRatios B t₀ a R)
    (noise : Tendsto (fun t => Real.sqrt t / (B t)^2) atTop (𝓝 0))
    (hs : t₀ ≤ s) (he : 0 < ε) :
    ∃ (S : ℝ) (L₀ : ℕ), s ≤ S ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ T : ℝ, S ≤ T ∧ (B T)^2 = (L:ℝ) ∧ B T = Real.sqrt (L:ℝ) ∧
        Real.sqrt T / L ≤ ε ∧
        ∀ v : ℝ → ℝ, (∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) →
          let gap := v (1 / Real.sqrt (L:ℝ)) - v 0
          0 < gap ∧ T * gap = Real.sqrt (L:ℝ) := by
  obtain ⟨_, _, T, _, sel⟩ := cm B t₀ a R hr
  obtain ⟨r, hnoise⟩ := eventually_atTop.mp (noise.eventually (Iic_mem_nhds he))
  let S := max s r
  have hS : t₀ ≤ S := hs.trans (le_max_left _ _)
  obtain ⟨L₀, w⟩ := exists_nat_gt ((B S)^2)
  refine ⟨S, L₀, le_max_left _ _, ?_⟩
  intro L hL
  have hw : (B S)^2 < (L:ℝ) := w.trans_le (Nat.cast_le.mpr hL)
  have mono (t : ℝ) (hu : t₀ ≤ t) (ht : t ≤ S) : (B t)^2 ≤ (B S)^2 :=
    pow_le_pow_left₀ (hr.2.2.2.1 t hu).le (hr.2.2.2.2.1 hu hS ht) 2
  obtain ⟨h0, _, hm, hsqrt, _, gap⟩ := sel L ((mono t₀ le_rfl hS).trans hw.le)
  have hTS : S ≤ T L := by
    apply le_of_not_gt
    intro h
    exact hw.not_ge (hm.symm.trans_le (mono _ h0 h.le))
  refine ⟨T L, hTS, hm, hsqrt, ?_, fun v hv => ⟨(gap v hv).1, (gap v hv).2.2.1⟩⟩
  rw [← hm]
  exact hnoise _ ((le_max_right _ _).trans hTS)

end TetrominoDeposition.Ring.ScaleAssembly
