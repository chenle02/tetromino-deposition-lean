/-
Le Chen. The tilt gap and uniqueness at a matched circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Matching

/-- At any time with the given spatial scale, the inverse identity
has the same positive coefficient of time. Cancellation gives uniqueness. -/
lemma velocity_gap {B v : ℝ → ℝ} {t₀ T : ℝ} {L : ℕ}
    (hp : ∀ t, t₀ ≤ t → 0 < B t) (ht : 0 < T) (hT : t₀ ≤ T)
    (hb : B T = Real.sqrt (L:ℝ))
    (hv : ∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) :
    let gap := v (1 / Real.sqrt (L:ℝ)) - v 0
    0 < gap ∧ B T / T = gap ∧ T * gap = Real.sqrt (L:ℝ) ∧
      ∀ t : ℝ, t₀ ≤ t → ((B t)^2 = (L:ℝ) ↔ t = T) := by
  let g := v (1 / Real.sqrt (L:ℝ)) - v 0
  have he := hv T hT
  rw [hb] at he
  have hd : B T / T = g :=
    (div_eq_iff ht.ne').mpr (hb.trans (he.symm.trans (mul_comm T g)))
  have hg : 0 < g := (div_pos (hp T hT) ht).trans_eq hd
  refine ⟨hg,hd,he,?_⟩
  intro t ht'
  constructor
  · intro hw
    have hbt := (Real.sqrt_sq (hp t ht').le).symm.trans (congrArg Real.sqrt hw)
    have h := hv t ht'
    rw [hbt] at h
    exact mul_right_cancel₀ hg.ne' (h.trans he.symm)
  · rintro rfl
    rw [hb, Real.sq_sqrt (Nat.cast_nonneg _)]

end TetrominoDeposition.Ring.Matching
