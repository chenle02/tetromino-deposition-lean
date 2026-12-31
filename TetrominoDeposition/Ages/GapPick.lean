/-
Le Chen. A small energy drop far inside a list of comparable slopes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapIndex
public import TetrominoDeposition.Ages.GapListEnergy
import Mathlib.Tactic.Linarith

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

lemma gap_pick (G : X.GapSetup ν cap) (ht : X.HitList cap T) (hl : X.LongLists cap T)
    (J : ℕ) (hd : 0 < δ) (P : ℕ) :
    ∃ (i j n : ℕ) (b : ℝ), P ≤ j ∧ 0 < b ∧ b ≤ X.slope 0 (1/8) cap (T j) ∧
      X.slope 0 (1/8) cap (T j) ≤ 2*b ∧ X.slope 0 (1/8) cap (T i) = 2*b ∧
      X.envelope 0 (1/8) (T i) ≤ δ*X.envelope 0 (1/8) (T j) ∧
      (2:ℝ)^n ≤ X.width 0 (1/8) cap (T j) ∧ X.width 0 (1/8) cap (T j) < 2*(2:ℝ)^n ∧
      J ≤ n ∧ gapEnergy ν b (n-J) ≤ 1+4*G.D ∧
      gapEnergy ν b (n-J) - gapEnergy ν b (n+1) ≤ δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+4*G.D)/δ)
  have hbound := (div_lt_iff₀ hd).mp hm
  have hm' : 1 ≤ m := by
    by_contra! hn
    have he : m = 0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hbound
    linarith only [hbound,G.hD]
  obtain ⟨N,hN,hpow⟩ := ((eventually_ge_atTop (J+1+P)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (1/δ)))).exists
  obtain ⟨i,hi⟩ := hl (m*N) (Nat.mul_pos hm' (by omega))
  obtain ⟨f,hf,hf',hstep⟩ := ht.dyadic G
  let b := X.slope 0 (1/8) cap (T i)/2
  have hb : 0 < b := half_pos (G.H_pos (ht.one i))
  have he : X.slope 0 (1/8) cap (T i) = 2*b := (mul_div_cancel₀ _ two_ne_zero).symm
  have hw : X.width 0 (1/8) cap (T i) ≤ (2:ℝ)^(f i+1) := by rw [pow_succ']; exact (hf' i).le
  have h₀ := G.energy_at (ht.one i) hw hb he.le
  have ha := gap_energy_anti G.limit G.inv b
  obtain ⟨j,hj,hj',hn,hn',hd'⟩ := gap_index f hstep ha (gap_energy_nonneg ν b)
    (show J+1 ≤ N by omega) (h₀.trans_lt hbound)
  refine ⟨i,j,f j,b,by omega,hb,hi.le.trans (ht.anti hj'),
    (ht.anti (show i ≤ j by omega)).trans_eq he,he,?_,hf j,hf' j,hn,
    (ha hn').trans h₀,hd'⟩
  have hp : 1 ≤ δ*2^(j-i) := (div_le_iff₀' hd).mp
    (hpow.trans (pow_le_pow_right₀ one_le_two (show N ≤ j-i by omega)))
  have hg := ht.grow i (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at hg
  exact (le_mul_of_one_le_left (G.B_pos (ht.one i)).le hp).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hg hd.le))

end Diagram

end TetrominoDeposition.Ages
