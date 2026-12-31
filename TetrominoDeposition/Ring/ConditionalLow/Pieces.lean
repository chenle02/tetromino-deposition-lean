/-
Le Chen. Adding the shortfalls on equal intervals for a path that stays inside. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Translate
public import TetrominoDeposition.Ring.ConditionalExit.Distance
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box

def cut (s : Time) (k i : ℕ) : Time := (i : Time) * (s / (k : Time))

lemma cut_mono (s : Time) (k : ℕ) : Monotone (cut s k) := by
  intro i j hij
  unfold cut
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) bot_le

lemma duration (s : Time) (k i : ℕ) :
    (cut s k (i+1) : ℝ) - cut s k i = (s : ℝ) / (k : ℝ) := by
  have hs : cut s k (i+1) = cut s k i + s / (k : Time) := by
    simp only [cut,Nat.cast_succ,add_mul,one_mul]
  rw [hs,NNReal.coe_add,add_sub_cancel_left,NNReal.coe_div,NNReal.coe_natCast]

private lemma piece_sum {s : Time} {k : ℕ} {n : Counts} {m : Cell.Bits} {W h : ℝ}
    (hc : ∀ i < k, blocked (cut s k i) (cut s k (i+1)) W h n m) :
    ∀ j : ℕ, j ≤ k → ∀ (x y q : ℤ) (V : Set ℤ), (∀ z ∈ V, |(z : ℝ)| ≤ W) →
      traceLine n m 0 (Ioc 0 (cut s k j)) x y q V → (q : ℝ) ≤ j*h := by
  intro j
  induction j with
  | zero =>
    intro _ x y q V _ path
    rw [show cut s k 0 = 0 by simp [cut]] at path
    have no : ∀ u ∈ Ioc (0 : Time) 0, ¬ring n x u := fun _ hu => (hu.1.not_ge hu.2).elim
    obtain ⟨_,rfl,_⟩ := (route_empty no).mp path
    simp
  | succ j ih =>
    intro hj x y q V hv path
    obtain ⟨z,r,l,U,A,late,early,rfl,rfl⟩ :=
      trace_cut bot_le (cut_mono s k (Nat.le_succ j)) path
    have hr := hc j hj x z r U (hv x (Or.inl late.mem)) late
    have hl := ih (Nat.le_of_succ_le hj) z y l A (fun i hi => hv i (Or.inr hi)) early
    rw [Int.cast_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hl hr

/-- A path beating the requested bound cannot leave the common band.
Each piece thus starts at a site covered by its shortfall test. -/
lemma combine {s : Time} {k : ℕ} {n : Counts} {m : Cell.Bits} {v b d D K W e : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hK : K ≤ (1/8)*d) (hw : d*b^2 ≤ W)
    (he : K*b ≤ (k : ℝ)*e) (hf : ¬ Escape.far 0 s v b 0 D d n m)
    (hc : ∀ i < k, blocked (cut s k i) (cut s k (i+1)) W (v*((s : ℝ)/(k : ℝ))-e) n m) :
    blocked 0 s (D*b^2) (v*(s : ℝ)-K*b) n m := by
  intro x y q V hx path
  apply le_of_not_gt
  intro hq
  have confined (z : ℤ) (hz : z ∈ V) : |(z : ℝ)| ≤ W := by
    apply le_of_not_gt
    intro hout
    apply hf
    refine ⟨x,y,q,V,by simpa using hx,path,?_,z,hz,by simpa using hw.trans hout.le⟩
    rw [NNReal.coe_zero,sub_zero]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hK hb.le) _).trans_lt hq
  have end_eq : cut s k k = s := by
    rw [cut,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  have hp : traceLine n m 0 (Ioc 0 (cut s k k)) x y q V := by rwa [end_eq]
  have hs := piece_sum hc k le_rfl x y q V confined hp
  rw [mul_sub,mul_left_comm (k : ℝ) v,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')] at hs
  exact hq.not_ge (hs.trans (sub_le_sub_left he _))

end TetrominoDeposition.Ring.Shortfall
