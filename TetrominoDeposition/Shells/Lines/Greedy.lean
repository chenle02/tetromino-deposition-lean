/-
Le Chen. X09: with the level of each panel chosen by the test before it, all least costs in
the tube stay near their targets. The two halves of E:tt-correct are the hypotheses. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Levels
public import TetrominoDeposition.Shells.Lines.Step
public import TetrominoDeposition.Shells.Lines.Account

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open GainLinks (Links)

variable {Y : AxisZ} {a s v : ℝ} {J : ℕ → Set ℤ} {x₀ : ℤ}

/-- The upper half for the least costs. The 1 is for rounding the reward. -/
theorem Best.up (cut : Cutting Y) {n : ℕ} {y y' i k k' : ℤ} {h h' h'' r r' g w : ℝ}
    (hb : Best a s v J x₀ n y k Y) (hb' : Best a s v J x₀ (n+1) y' k' Y) (hs : h+h'+h'' = s)
    (h₁ : Links (a+n*s) h v r {y} {i} (J n) Y) (h₂ : Return v (a+n*s+h) h' w g i Y)
    (hw : siteWindow i w ⊆ J n) (h₃ : Links (a+n*s+h+h') h'' v r' {i} {y'} (J n) Y) :
    v*((n+1:ℕ)*s)-k' ≤ v*(n*s)-k+(r-g+r')+1 := by
  have hr := hb'.2 _ (reach_step (k' := k+⌊v*s-(r-g+r')⌋) cut hs hb.1 h₁ h₂ hw h₃ (by
    rw [add_sub_cancel_left]
    linarith [Int.floor_le (v*s-(r-g+r'))]))
  have hf := Int.lt_floor_add_one (v*s-(r-g+r'))
  have hr' : (k:ℝ)+⌊v*s-(r-g+r')⌋ ≤ k' := by exact_mod_cast hr
  push_cast
  linarith

/-- E:tt-track for the greedy choice e. Level one is e j = true, with the bounds G₁ and R₁,
and level two has G₂ and R₂. m is the last panel with a used launch before panel j. -/
theorem greedy {y k : ℕ → ℤ} {T : ℕ → ℝ} {e : ℕ → Bool} {K : ℕ}
    {R₁ R₂ G₁ G₂ L C b : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R₁)
    (hR₂ : 20*R₁ ≤ R₂) (hG₁ : C*L ≤ G₁) (hG : G₁ ≤ G₂) (hG₂ : 10*R₁ ≤ G₂)
    (hLR : (1+2*C)*L ≤ R₁) (hy : y 0 = x₀) (hT₀ : T 0 = 0)
    (hT : ∀ j < K, 3*R₁*b ≤ T j-T (j+1) ∧ T j-T (j+1) ≤ 5*R₁*b)
    (best : ∀ j ≤ K, Best a s v J x₀ j (y j) (k j) Y)
    (lev : ∀ j < K, (e j = true ↔ Reach a s v J x₀ j (y j) ⌈v*(j*s)-T j⌉ Y))
    (up : ∀ j < K, v*((j+1:ℕ)*s)-k (j+1) ≤ v*(j*s)-k j-(if e j then G₁ else G₂)*b)
    (down : ∀ j < K, ∃ m ≤ j, v*(m*s)-k m-L*b-C*L*Real.sqrt ((j-m:ℕ)+2)*b-
      (if e j then R₁ else R₂)*b ≤ v*((j+1:ℕ)*s)-k (j+1)) :
    ∀ j ≤ K, |v*(j*s)-k j-T j| ≤ 3*R₂*b := by
  have hG₀ : 0 ≤ G₁ := (mul_nonneg hC hL).trans hG₁
  have low : ∀ j < K, -((if e j then R₁ else R₂)+(1+2*C)*L)*b ≤
      v*((j+1:ℕ)*s)-k (j+1)-(v*(j*s)-k j) := by
    intro j hj
    obtain ⟨m,hm,hd⟩ := down j hj
    have h := correct_lower (U := fun i => v*(i*s)-k i) (R := if e j then R₁ else R₂)
      (H := 2*G₁) (u := v*((j+1:ℕ)*s)-k (j+1)) m (j-m) hb hC hL (by linarith) (fun i h₁ h₂ => ?_) hd
    · rw [Nat.add_sub_of_le hm] at h
      exact h
    · have h₃ := up i (by omega)
      have h₄ : G₁ ≤ if e i then G₁ else G₂ := by split_ifs <;> linarith
      have h₅ := mul_le_mul_of_nonneg_right h₄ hb
      linarith
  have hLb := mul_le_mul_of_nonneg_right hLR hb
  refine tracked hR hR₂ hb hy hT₀ best hT (fun j hj hr => ?_) (fun j hj hr => ?_)
  · have he : e j = true := (lev j hj).mpr hr
    have h₁ := low j hj
    have h₂ := up j hj
    rw [ite_eq_left he] at h₁ h₂
    have h₃ := mul_nonneg hG₀ hb
    exact ⟨by linarith,by linarith⟩
  · have he : ¬ e j = true := fun h => hr ((lev j hj).mp h)
    have h₁ := low j hj
    have h₂ := up j hj
    rw [ite_eq_right he] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_right hG₂ hb
    have h₄ : R₁*b ≤ R₂*b := mul_le_mul_of_nonneg_right (by linarith) hb
    exact ⟨by linarith,by linarith⟩

end TetrominoDeposition.Shells.Lines
