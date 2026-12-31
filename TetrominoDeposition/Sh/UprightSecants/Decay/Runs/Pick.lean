/- Le Chen. I4b, following SQ1 Q5d (b). Find a small energy drop deep in a run. Adapted from
Ages/GapPick and GapPickProfile. Adapted from Sh/Decay/Runs/Pick.lean for the upright bar
(move reward 3/4).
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

lemma gap_pick (G : Data B h ν) (ht : HitList L B h T) (hl : LongLists h T)
    (J : ℕ) (hd : 0 < δ) (P : ℕ) :
    ∃ (i j n : ℕ) (b : ℝ), P ≤ j ∧ 0 < b ∧ b ≤ h (T j) ∧
      h (T j) ≤ 2*b ∧ h (T i) = 2*b ∧
      B (T i) ≤ δ*B (T j) ∧
      (2:ℝ)^n ≤ Upright.Scale.reach B h (T j) ∧ Upright.Scale.reach B h (T j) < 2*(2:ℝ)^n ∧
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
  obtain ⟨f,hf,hf',hstep⟩ := dyadic ht G
  let b := h (T i)/2
  have hb : 0 < b := half_pos (G.H_pos (ht.one i))
  have he : h (T i) = 2*b := (mul_div_cancel₀ _ two_ne_zero).symm
  have hw : Upright.Scale.reach B h (T i) ≤ (2:ℝ)^(f i+1) := by rw [pow_succ']; exact (hf' i).le
  have h₀ := G.energy_at (ht.one i) hw hb he.le
  have ha := gap_energy_anti G.pinned b
  obtain ⟨j,hj,hj',hn,hn',hd'⟩ := gap_index f hstep ha (gap_energy_nonneg ν b)
    (show J+1 ≤ N by omega) (h₀.trans_lt hbound)
  refine ⟨i,j,f j,b,by omega,hb,hi.le.trans (ht.anti hj'),
    (ht.anti (show i ≤ j by omega)).trans_eq he,he,?_,hf j,hf' j,hn,
    (ha hn').trans h₀,hd'⟩
  have hp : 1 ≤ δ*2^(j-i) := (div_le_iff₀' hd).mp
    (hpow.trans (pow_le_pow_right₀ one_le_two (show N ≤ j-i by omega)))
  have hg := list_grow ht i (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at hg
  exact (le_mul_of_one_le_left (G.B_pos (ht.one i)).le hp).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hg hd.le))

lemma gap_pick_profile (G : Data B h ν) (ht : HitList L B h T) (hl : LongLists h T)
    (J : ℕ) (hd : 0 < δ) (P : ℕ) :
    ∃ (j n : ℕ) (b : ℝ), P ≤ j ∧ 0 < b ∧ b ≤ h (T j) ∧
      h (T j) ≤ 2*b ∧ (2:ℝ)^n ≤ Upright.Scale.reach B h (T j) ∧
      Upright.Scale.reach B h (T j) < 2*(2:ℝ)^n ∧ J ≤ n ∧
      (∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ (1+2*G.D)*b*(δ*Upright.Scale.reach B h (T j)+|(i:ℝ)|)) ∧
      gapEnergy ν b (n-J) ≤ 4*(1+2*G.D)+2 ∧ gapEnergy ν b (n-J)-gapEnergy ν b (n+1) ≤ δ := by
  obtain ⟨i,j,n,b,hj,hb,hl,hu,he,h₀,hw,hw',hn,hg,hg'⟩ := gap_pick G ht hl J hd P
  have hD := G.hD
  refine ⟨j,n,b,hj,hb,hl,hu,hw,hw',hn,?_,by linarith only [hg,hD],hg'⟩
  intro x
  have hh := G.past (ht.one i) x
  rw [he] at hh
  rw [← G.WH (ht.one j)] at h₀
  have hw₀ := G.W_pos (ht.one j)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu hw₀.le) hd.le)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hD.le,
    mul_nonneg hb.le (abs_nonneg (x:ℝ)),mul_pos hb (mul_pos hd hw₀)]

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
