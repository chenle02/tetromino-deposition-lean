/- Le Chen. I4b, following SQ1 Q5d (b). Record times diverge. Diagonal selection adapted
from Ages/GapChoose. Adapted from Sh/Decay/Runs/Choose.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Levels

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

variable {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {T : ℕ → Time}
  {t : Time} {δ b : ℝ} {n : ℕ}

lemma record_grow (G : Data B h ν) (ht : HitList L B h T) :
    Tendsto T atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)
  filter_upwards [hpow.eventually_gt_atTop (B a)] with i hi
  have hg := list_grow ht 0 i
  rw [Nat.zero_add] at hg
  have hB := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^i) (G.B_one (ht.one 0))).trans hg
  exact le_of_not_gt fun h' => (hi.trans_le hB).not_ge (G.mono (ht.one i) h'.le)

lemma gap_choose (G : Data B h ν) (ht : HitList L B h T)
    (hp : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ P : ℕ, ∃ j n : ℕ,
      P ≤ j ∧ (2:ℝ)^n ≤ Upright.Scale.reach B h (T j) ∧
      Upright.Scale.reach B h (T j) < 2*(2:ℝ)^n ∧
      ∀ i : ℤ, |(i:ℝ)| ≤ A*Upright.Scale.reach B h (T j) →
        let s := h (T j)
        ν.real {P | ε*B (T j) < |P i-rowSlope s n P*i*s|} ≤ ε) :
    Nonempty (Row L B h ν) := by
  have hν := G.pinned.prob
  choose j n hj hl hu he using fun m : ℕ =>
    hp ((m:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg m)) (1/((m:ℝ)+1)) (by positivity) m
  have hlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  refine ⟨⟨T ∘ j,n,fun m => ht.one _,(record_grow G ht).comp hlim,
    fun _ => ht.record _,hl,hu,?_⟩⟩
  intro A _ ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max A (1/ε)))] with m hm
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm
  have h₁ : A ≤ (m:ℝ)+1 := ha.trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : 1/((m:ℝ)+1) ≤ ε :=
    (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hε).mp
      (hb.trans (le_add_of_nonneg_right zero_le_one)))
  dsimp only [Function.comp_apply]
  intro i hi
  have hi' := hi.trans (mul_le_mul_of_nonneg_right h₁ (G.W_pos (ht.one _)).le)
  refine le_trans ?_ ((he m i hi').trans h₂)
  exact measureReal_mono fun _ hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₂ (G.B_pos (ht.one _)).le) hz

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
