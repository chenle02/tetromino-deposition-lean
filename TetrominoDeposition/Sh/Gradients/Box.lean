/-
Le Chen. I12c. One ordinary interval event gives the window bounds at every grid time.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Exchange.Weights (width_mono param_le ell ell_ge)

def param (S : Scales) := 5+Real.log (4+1/S.W S.t₀)
def budget (S : Scales) (Q : ℕ) := param S * ell Q ^ 2
def side (S : Scales) (Q : ℕ) := 1+(Q:ℝ)^2/S.W S.t₀+1

variable {g : ℝ → ℝ} {Q w p m : ℕ} {C : ℝ}

lemma start_width (h : S.Physical g) : 0 < S.W S.t₀ :=
  pow_pos (h.pos _ (one_pos.trans_le h.t₀_ge)) 2

lemma param_one (h : S.Physical g) : 1 ≤ param S := by
  have h₀ := start_width h
  have ht := Real.log_nonneg (show 1 ≤ 4+1/S.W S.t₀ by
    linarith [show 0 < 1/S.W S.t₀ by positivity])
  unfold param
  linarith

lemma box (U : UprightPaths.{u}) (hs : S.Physical g) (hC : 1 ≤ C)
    (hw : 1 ≤ w) (hwQ : w ≤ Q) (ht : S.t₀ ≤ w)
    (hm : C * budget S Q ^ m ≤ w)
    (hr : g 0 * w + (C * budget S Q ^ p)*S.B w ≤ R)
    (sl : SlabBound.{u} 0 Q (C * Real.exp (-ell Q ^ 2))
      (OrdinarySlab S (g 0) 1 C p m 0 Q 0 (ell Q ^ 2))) :
    Test.{u} (fun n => AllFront n Q w (C * budget S Q ^ p * S.W w) R)
      (C * Real.exp (-ell Q ^ 2)) := by
  obtain ⟨A,hA,_,hB,h⟩ := sl
  refine ⟨A,hA,?_,hB⟩
  intro n hn h₁ k hk hkQ x hx
  have hQ : 1 ≤ Q := hw.trans hwQ
  have hQ₀ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hw₀ : (1:ℝ) ≤ w := by exact_mod_cast hw
  have h₀ := start_width hs
  have hW := width_mono hs (ht.trans (Nat.cast_le.mpr hwQ))
  have hB' := hs.pos w (by linarith)
  let D := side S Q
  have hD : 1 ≤ D := by
    have h' : 0 ≤ (Q:ℝ)^2/S.W S.t₀ := by positivity
    unfold D side
    linarith
  have fit : |(x:ℝ)-0| ≤ D*S.W Q := by
    rw [sub_zero]
    have he : (Q:ℝ)^2/S.W S.t₀*S.W S.t₀ = (Q:ℝ)^2 := div_mul_cancel₀ _ h₀.ne'
    refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ D)))
    unfold D side
    linarith [show (Q:ℝ) ≤ (Q:ℝ)^2 by nlinarith]
  let Z := ell Q^2 + Real.log (2+(Q:ℝ)/w) + Real.log (2+D)
  have hz : 0 ≤ Z := by
    have h₁ := Real.log_nonneg (show 1 ≤ 2+(Q:ℝ)/w by
      linarith [show 0 ≤ (Q:ℝ)/w by positivity])
    have h₂ := Real.log_nonneg (show 1 ≤ 2+D by linarith)
    unfold Z
    positivity
  have hz' : Z ≤ budget S Q := by
    unfold Z D side
    rw [← add_assoc (2:ℝ) _ 1]
    exact param_le hQ h₀ hw₀ (Nat.cast_nonneg _) (by nlinarith : (Q:ℝ) ≤ (Q:ℝ)^2)
  have hp (i : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' i)
    (show 0 ≤ C by linarith)
  have h₃ : time (pre k) = -(k:ℝ) := by simp [pre,before,time]
  have h₄ : time (post 0) = 0 := by simp [post,after,time]
  have h₅ : time (post 0) - time (pre k) = (k:ℝ) := by rw [h₃,h₄]; ring
  have hk' : (k:ℝ) ≤ Q := Nat.cast_le.mpr hkQ
  have hI : inside 0 Q (pre k) (post 0) := by
    refine ⟨terminal _,?_,?_⟩ <;> simp only [NNReal.coe_zero,h₃,h₄] <;> linarith
  have hE := h n hn h₁ D w hD ht ((hp m).trans hm) _ _ hI
    ((Nat.cast_le.mpr hk).trans_eq h₅.symm) (h₅.trans_le hk')
  exact front U hn hk hB'.le (mul_le_mul_of_nonneg_right (hp p) (sq_nonneg _))
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp p) hB'.le)).trans hr)
    (hE.1 x fit).1

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
