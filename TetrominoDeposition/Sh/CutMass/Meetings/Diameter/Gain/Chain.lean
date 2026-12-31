/- Le Chen. IV.1(1). Join successive short connections in the common outer interval. Book,
Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Insert
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Ramp.Amplify

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Region ClockLaw)
open Crossing.Confined
open Refill (cost)

universe u

variable {n r : ℕ} {h x i j : ℤ}

/-- Some centre on the fixed grid lies within one step. -/
lemma centre (hh : 0 ≤ h) (hi : |i-x| ≤ (n:ℤ)*h) :
    ∃ k ∈ Finset.Icc (-(n:ℤ)) n, |i-(x+k*h)| ≤ h := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simp only [Nat.cast_zero,zero_mul,add_zero] at hi ⊢
    exact hi.trans hh
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hi
    by_cases hc : |i-x| ≤ (n:ℤ)*h
    · obtain ⟨k,hk,hd⟩ := ih hc
      rw [Finset.mem_Icc] at hk
      exact ⟨k,Finset.mem_Icc.mpr (by omega),hd⟩
    rcases le_total x i with hp | hp
    · refine ⟨(n:ℤ)+1,Finset.mem_Icc.mpr (by omega),?_⟩
      rw [add_mul,one_mul]
      simp only [abs_le] at hi hc ⊢
      omega
    · refine ⟨-((n:ℤ)+1),Finset.mem_Icc.mpr (by omega),?_⟩
      rw [neg_mul,add_mul,one_mul]
      simp only [abs_le] at hi hc ⊢
      omega

/-- Move toward the target by at most one step, allowing zero moves. -/
lemma next_site (hh : 0 ≤ h) (hi : |i-x| ≤ (n:ℤ)*h) (hj : |j-x| ≤ (n:ℤ)*h)
    (hd : |i-j| ≤ ((r:ℤ)+1)*h) :
    ∃ y : ℤ, |y-x| ≤ (n:ℤ)*h ∧ |i-y| ≤ h ∧ |y-j| ≤ (r:ℤ)*h := by
  rw [add_mul,one_mul] at hd
  have hr := mul_nonneg (Int.natCast_nonneg r) hh
  refine ⟨min (i+h) (max (i-h) j),?_⟩
  simp only [abs_le] at hi hj hd ⊢
  omega

lemma cost_join (v : ℝ) {p q : History} (he : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  simp only [Refill.cost,Anchor.pay,History.duration,History.join,List.length_append,
    Nat.cast_add,he]
  ring

variable {s b v a : ℝ} {X : AxisZ} {J : Set ℤ}

def Short (X : AxisZ) (J : Set ℤ) (x h : ℤ) (n : ℕ) (s v b a : ℝ) : Prop :=
  ∀ i j : ℤ, |i-x| ≤ (n:ℤ)*h → |i-j| ≤ h →
    link (before a) (before (a+s)) J i j v (-b) X

lemma chain (hh : 0 ≤ h) (hr : 1 ≤ r)
    (steps : ∀ l : ℕ, l < r → Short X J x h n s v b (a+l*s))
    (hi : |i-x| ≤ (n:ℤ)*h) (hj : |j-x| ≤ (n:ℤ)*h) (hd : |i-j| ≤ (r:ℤ)*h) :
    link (before a) (before (a+r*s)) J i j v (-(r*b)) X := by
  induction r generalizing a i with
  | zero => omega
  | succ r ih =>
    have h₀ := steps 0 (Nat.zero_lt_succ _)
    simp only [Nat.cast_zero,zero_mul,add_zero] at h₀
    by_cases he : r = 0
    · subst r
      simp only [Nat.cast_one,one_mul,Nat.zero_add] at hd ⊢
      exact h₀ i j hi hd
    rw [Nat.cast_succ] at hd
    obtain ⟨y,hy,hi',hy'⟩ := next_site hh hi hj hd
    obtain ⟨p,⟨hp,hpi,hpy⟩,hcp,hp'⟩ := h₀ i y hi hi'
    have hrest : ∀ l : ℕ, l < r → Short X J x h n s v b (a+s+l*s) := by
      intro l hl
      rw [show a+s+l*s = a+((l+1:ℕ):ℝ)*s by push_cast; ring]
      exact steps (l+1) (Nat.succ_lt_succ hl)
    obtain ⟨q,⟨hq,hqy,hqj⟩,hcq,hq'⟩ := ih (by omega) hrest hy hy'
    have heq := hpy.trans hqy.symm
    have hc := CuttingPlanarity.cutting X
    obtain ⟨ha,hf⟩ := Diameter.splice_two hc hp hq heq
    rw [Nat.cast_succ,show a+((r:ℝ)+1)*s = a+s+r*s by ring]
    refine ⟨p.join q,⟨ha,hpi,hf.trans hqj⟩,Interior.cyl_join hc hp hq heq hcp hcq,?_⟩
    rw [cost_join v (hp.2.2.trans hq.2.1.symm)]
    linarith only [hp',hq']

end TetrominoDeposition.Sh.Ramp.Amplify
