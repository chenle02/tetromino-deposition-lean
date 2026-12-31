/-
Le Chen. Dyadic time grids and outward rounding at the two endpoint layers. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Target
public import TetrominoDeposition.Graphical.Refinement
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Box

open Graphical

lemma grid_mono (s t : Time) (k : ℕ) : Monotone (grid s t k) :=
  tick_mono s ((t-s)/2^k)

lemma grid_refine (s t : Time) {j k : ℕ} (h : j ≤ k) (i : ℕ) :
    grid s t k (i*2^(k-j)) = grid s t j i := by
  have hp : (2 : Time)^k = 2^j * 2^(k-j) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  rw [grid,grid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,hp,← div_div,
    mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

/-- Use the strictly preceding grid point even for a launch on the grid.
At s the outer interval already excludes the launch. -/
private lemma bracket {s t u : Time} (k : ℕ) (hs : s ≤ u) (ht : u ≤ t) :
    ∃ p q : ℕ, q ≤ 2^k ∧ grid s t k p ≤ u ∧ (s < u → grid s t k p < u) ∧
      u ≤ grid s t k p + (t-s)/2^k ∧ u ≤ grid s t k q ∧ grid s t k q ≤ u + (t-s)/2^k := by
  let r := (t-s)/2^k
  rcases hs.eq_or_lt with heq|hu
  · subst u
    refine ⟨0,0,Nat.zero_le _,?_⟩
    rw [show grid s t k 0 = s by simp [grid]]
    exact ⟨le_rfl,id,le_self_add,le_rfl,le_self_add⟩
  have he : tick s r (2^k) = t := by
    rw [tick,Nat.cast_pow,Nat.cast_ofNat]
    unfold r
    rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),add_tsub_cancel_of_le (hu.le.trans ht)]
  obtain ⟨p,hp,hl,hr⟩ := locate hu (ht.trans_eq he.symm)
  refine ⟨p,p+1,hp,hl.le,fun _ => hl,?_,hr,?_⟩
  · rwa [tick_succ] at hr
  · change tick s r (p+1) ≤ u + r
    rw [tick_succ]
    exact add_le_add_left hl.le r

lemma round_grid {s t a b : Time} (k : ℕ) (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t) :
    ∃ p q : ℕ, p ≤ q ∧ q ≤ 2^k ∧ s ≤ grid s t k p ∧ grid s t k p ≤ a ∧
      (s < a → grid s t k p < a) ∧ b ≤ grid s t k q ∧
      (grid s t k q : ℝ) - grid s t k p ≤ ((b : ℝ) - a) + 2 * (((t-s)/2^k : Time) : ℝ) := by
  obtain ⟨p,_,_,hpa,hlt,ha,_,_⟩ := bracket k hs (hab.trans ht)
  obtain ⟨_,q,hq,_,_,_,hbq,hb⟩ := bracket k (hs.trans hab) ht
  have hsp : s ≤ grid s t k p := le_self_add
  have hlen : (grid s t k q : ℝ) - grid s t k p ≤
      ((b : ℝ) - a) + 2 * (((t-s)/2^k : Time) : ℝ) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add] at ha hb
    linarith only [ha,hb]
  rcases le_total p q with hpq|hqp
  · exact ⟨p,q,hpq,hq,hsp,hpa,hlt,hbq,hlen⟩
  have he := (grid_mono s t k hqp).antisymm (hpa.trans (hab.trans hbq))
  rw [← he] at hsp hpa hlt hlen
  exact ⟨q,q,le_rfl,hq,hsp,hpa,hlt,hbq,hlen⟩

end TetrominoDeposition.Ring.Box
