/-
Le Chen. One correction on a line, and the accounting over groups and gaps. Book, Chapter
16 (E:tt-correct).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset

namespace TetrominoDeposition.Shells.Lines

/-- Panels that each save at least h save at least n h together. -/
theorem saved {U : ℕ → ℝ} {h : ℝ} (a n : ℕ)
    (hU : ∀ i, a ≤ i → i < a+n → U (i+1) ≤ U i-h) : U (a+n) ≤ U a-n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun i ha hi => hU i ha (by omega)
    have h₂ := hU (a+n) (by omega) (by omega)
    rw [← Nat.add_assoc]
    push_cast
    linarith only [h₁,h₂]

/-- The lower bound of E:tt-correct. The last addition before panel j+1 is in panel a,
and n panels lie between. The savings there absorb the square root of the old costs. -/
theorem correct_lower {U : ℕ → ℝ} {R H L C b u : ℝ} (a n : ℕ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hH : 2*C*L ≤ H) (hs : ∀ i, a ≤ i → i < a+n → U (i+1) ≤ U i-H/2*b)
    (hu : U a-L*b-C*L*Real.sqrt (n+2)*b-R*b ≤ u) :
    -(R+(1+2*C)*L)*b ≤ u-U (a+n) := by
  have h₁ := saved a n hs
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hr : Real.sqrt ((n:ℝ)+2) ≤ n+2 := by
    rw [Real.sqrt_le_left (by linarith only [hn])]
    nlinarith only [hn]
  have hq : C*L*Real.sqrt ((n:ℝ)+2)*b ≤ C*L*(n+2)*b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (mul_nonneg hC hL)) hb
  have hw : 2*C*L*(n*b) ≤ H*(n*b) := mul_le_mul_of_nonneg_right hH (mul_nonneg hn hb)
  nlinarith only [h₁,hq,hw,hu]

/-- Costs of J groups and J+1 gaps, adjusted by the prescribed saving q per panel, of
which the group lengths and the gaps use K in all. -/
theorem total {J : ℕ} {K q D E : ℝ} {g len ω : Fin J → ℝ} {c m : Fin (J+1) → ℝ}
    (hK : 0 < K) (hD : 0 ≤ D) (hlen : ∀ i, 0 ≤ len i ∧ len i ≤ K) (hω : ∀ i, |ω i| ≤ D)
    (hsum : ∑ i, len i+∑ j, m j = K)
    (hg : ∀ i, (-q+ω i/K)*len i-E ≤ g i) :
    -(q*K)-J*(D+E)+∑ j, (c j+q*m j) ≤ ∑ i, g i+∑ j, c j := by
  have h₁ : ∀ i, -q*len i-(D+E) ≤ g i := by
    intro i
    have h := hg i
    have hw : -D ≤ ω i/K*len i := by
      have hr : 0 ≤ len i/K ∧ len i/K ≤ 1 :=
        ⟨div_nonneg (hlen i).1 hK.le,(div_le_one hK).2 (hlen i).2⟩
      have ho := (abs_le.mp (hω i)).1
      rw [div_mul_eq_mul_div,mul_div_assoc]
      nlinarith only [ho,hr.1,hr.2,hD]
    linarith only [h,hw]
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ univ) => h₁ i
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  rw [sum_add_distrib,← mul_sum]
  have h₃ : q*∑ i, len i+q*∑ j, m j = q*K := by rw [← mul_add,hsum]
  linarith only [h₂,h₃]

/-- A segment of nearly full saving has one group: each inner gap is too dear. -/
theorem one_group {J : ℕ} {V T A O M : ℝ} {G : Fin (J+1) → ℝ} (hJ : 0 < J) (hA : 0 ≤ A)
    (hV : -T-J*A+∑ j, G j ≤ V) (h₀ : -O ≤ G 0) (h₁ : -O ≤ G (Fin.last J))
    (hG : ∀ j, j ≠ 0 → j ≠ Fin.last J → M ≤ G j) {W : ℝ} (hW : V ≤ -T+W)
    (hM : 2*A+|W|+2*O < M) (hO : 0 ≤ O) : J = 1 := by
  obtain ⟨n,rfl⟩ : ∃ n, J = n+1 := ⟨J-1,by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  exfalso
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc] at hV
  have hi : (n:ℝ)*M ≤ ∑ i : Fin n, G i.castSucc.succ := by
    have h := Finset.card_nsmul_le_sum (univ : Finset (Fin n))
      (fun i => G i.castSucc.succ) M fun i _ => hG _ (Fin.succ_ne_zero _) (by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega)
    simpa using h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : G (Fin.last n).succ = G (Fin.last (n+1)) := by rw [Fin.succ_last]
  rw [hl] at hV
  push_cast at hV
  have hw := le_abs_self W
  have hp : (n:ℝ)*(2*A+|W|+2*O) < n*M := mul_lt_mul_of_pos_left hM (by linarith only [hn'])
  have hr : |W|+2*O ≤ n*(|W|+2*O) :=
    le_mul_of_one_le_left (by linarith only [abs_nonneg W,hO]) hn'
  have ha : A ≤ n*A := le_mul_of_one_le_left hA hn'
  nlinarith only [hV,h₀,h₁,hi,hW,hw,hp,hr,ha]

/-- The adjusted cost of a gap of m panels grows with m, and an outside gap costs at least -2 C L
b. -/
theorem gap {R C L b c : ℝ} (m : ℕ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : C*L ≤ R)
    (hc : -(C*L*Real.sqrt (m+2)*b) ≤ c) : (3*R*m-2*C*L)*b ≤ c+4*R*b*m := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hr : Real.sqrt ((m:ℝ)+2) ≤ m+2 := by
    rw [Real.sqrt_le_left (by linarith only [hm])]
    nlinarith only [hm]
  have h₁ : C*L*Real.sqrt ((m:ℝ)+2)*b ≤ C*L*(m+2)*b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (mul_nonneg hC hL)) hb
  have h₂ : C*L*(m*b) ≤ R*(m*b) := mul_le_mul_of_nonneg_right hR (mul_nonneg hm hb)
  linarith only [h₁,h₂,hc]

end TetrominoDeposition.Shells.Lines
