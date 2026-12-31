/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ContactBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {α : unitInterval} {u : ℝ}
  {A : Finset ℤ} {F : Profile ℝ → ℝ}
  {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ}
  {s t T ε : ℝ} {n : ℕ}

lemma ReadComparison.descend (h : ReadComparison α u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (ih : belowFence d b ε s T (n+1)) : belowFence d b ε s T n := by
  intro A F hf hk
  obtain ⟨hc,f',hd⟩ := h.slope hf
  have h₀ := (hi hf).trans (fence_pos he (show 0 < (n:ℝ)+1 by positivity) (b F) s s).le
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary (f':=f')
    (hc.mono (show Icc s T ⊆ Ici 0 from fun _ hx => hs.trans hx.1))
    (fun x hx => (hd x (hs.trans hx.1)).1) h₀ (fence_deriv _ _ _ _) ?_ ht
  intro x hx eq
  exact lt_of_le_of_lt (hd x (hs.trans hx.1)).2 (h.contact he hw ih hf hk hx eq)

lemma ReadComparison.bound (h : ReadComparison α u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T-s)*supportRate ≤ 1)
    (hi : ∀ {A F}, LocalRead A F → d F s ≤ 0)
    (n : ℕ) : belowFence d b ε s T n := by
  obtain ⟨C,hc,hb⟩ := h.upper T
  obtain ⟨l,hl⟩ := exists_nat_gt (2*C/ε)
  let m := max n l
  intro A₀ F₀ hf₀ hk₀
  refine Nat.decreasingInduction (n:=m) (motive:=fun k _ => belowFence d b ε s T k)
    (fun _ _ => h.descend he hs hw hi) ?_ (le_max_left n l) hf₀ hk₀
  intro A F hf hk t ht
  refine (hb hf t (hs.trans ht.1) ht.2).trans
    (fence_large he (by simp) hc (by exact_mod_cast hk) ?_ _ ht.1)
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast le_max_right n l
  exact ((div_lt_iff₀ he).mp hl).le.trans (mul_le_mul_of_nonneg_right (by linarith) he.le)

end TetrominoDeposition.Cell
