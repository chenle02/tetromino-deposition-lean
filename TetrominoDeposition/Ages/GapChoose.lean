/-
Le Chen. Diagonal selection of record times for individual sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

lemma gap_record_grow (G : X.GapSetup ν cap) (ht : X.HitList cap T) :
    Tendsto T atTop atTop := by
  have hb (i : ℕ) : (2:ℝ)^i ≤ X.envelope 0 (1/8) (T i) := by
    have hg := ht.grow 0 i
    rw [Nat.zero_add] at hg
    exact (le_mul_of_one_le_right (by positivity) (G.B_one (ht.one 0))).trans hg
  have hC := add_pos one_pos G.hC
  have hm := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).atTop_div_const hC
  refine tendsto_atTop_mono ?_ hm
  intro i
  have ha := ht.one i
  have hs : Real.sqrt (T i) ≤ T i := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ha,
    by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans ha) ha⟩
  refine (div_le_iff₀' hC).mpr ?_
  exact (hb i).trans ((envelope_upper G.scores G.zero_band ha (by norm_num)).trans
    (mul_le_mul_of_nonneg_left hs hC.le))

lemma gap_choose (G : X.GapSetup ν cap) (ht : X.HitList cap T)
    (hp : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ P : ℕ, ∃ j n : ℕ,
      P ≤ j ∧ (2:ℝ)^n ≤ X.width 0 (1/8) cap (T j) ∧
      X.width 0 (1/8) cap (T j) < 2*(2:ℝ)^n ∧
      ∀ i : ℤ, |(i:ℝ)| ≤ A*X.width 0 (1/8) cap (T j) →
        let h := X.slope 0 (1/8) cap (T j)
        ν.real {P | ε*X.envelope 0 (1/8) (T j) < |P i-gapSlope h n P*i*h|} ≤ ε) :
    Nonempty (X.GapRow ν cap) := by
  have hν := G.limit.1
  choose j n hj hl hu he using fun m : ℕ =>
    hp ((m:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg m)) (1/((m:ℝ)+1)) (by positivity) m
  have hlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  refine ⟨⟨T ∘ j,n,fun m => ht.one _,(gap_record_grow G ht).comp hlim,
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

end Diagram

end TetrominoDeposition.Ages
