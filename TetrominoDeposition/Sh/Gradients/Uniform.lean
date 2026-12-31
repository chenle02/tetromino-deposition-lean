/-
Le Chen. I12c. A single clock test covers every layer of the polynomial box. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Box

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

open Exchange.Weights (tuned ell ell_ge ell_power ell_tendsto)

def Every (n : Counts) (Q : ℕ) (R : ℝ) :=
  ∀ c, Span c (post 0) → -time c ≤ Q →
    ∃ F : ℤ → ℝ, (∀ x, BestPay n c (post 0) x (F x)) ∧
    ∀ i j : ℤ, |(i:ℝ)|+3 ≤ Q → |i-j| ≤ 3 → |F i - F j| ≤ R

lemma every (U : UprightPaths.{u}) (hn : good n) {Q w : ℕ} {ρ : ℝ}
    (hw : 1 ≤ w) (hwQ : w ≤ Q) (hr : ρ ≤ Q) (hf : AllFront n Q w ρ R)
    (hl : Links n Q w ρ) : Every n Q R := by
  intro c hc ht
  choose F hF using best U hn hc
  refine ⟨F,hF,fun i j hi hij => ?_⟩
  have hd : |(i:ℝ)-j| ≤ 3 := by exact_mod_cast hij
  have hd' : |(j:ℝ)-i| ≤ 3 := by rwa [abs_sub_comm]
  have hi' : |(i:ℝ)| ≤ Q := by linarith
  have hj : |(j:ℝ)| ≤ Q := by
    have hz := abs_add_le ((j:ℝ)-i) i
    rw [sub_add_cancel] at hz
    linarith
  have h := compare U hn hf hl hw hwQ hr hc ht hi' hj hd (hF i) (hF j)
  have h' := compare U hn hf hl hw hwQ hr hc ht hj hi' hd' (hF j) (hF i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma uniform (U : UprightPaths.{u}) {g : ℝ → ℝ} (hs : S.Physical g)
    (ho : Intervals.{u} S (g 0)) :
    ∃ (A : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧ ∀ᶠ Q : ℕ in atTop,
      Test.{u} (fun n => Every n Q (B * ell Q ^ A))
        (C * Real.exp (-ell Q ^ 2) + 30 * (Q:ℝ)^3 * Real.exp (-ell Q ^ 2)) := by
  obtain ⟨C,p,m,hC,_,_,_,h⟩ := ho 1 le_rfl
  obtain ⟨r,hr,hl⟩ := rate.{u}
  obtain ⟨A,X,_,ht⟩ := tuned hs hr (show 0 ≤ C by linarith)
    (show 0 ≤ param S by linarith [param_one hs]) p (max m p)
  let B := |g 0| + 1 + r
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A+1,B,C,hB,by linarith,?_⟩
  filter_upwards [ell_tendsto.eventually_ge_atTop X,eventually_ge_atTop 1,
    ell_power (A+1) 1,ell_power (A+1) r] with Q hX hQ h₀ h₁
  obtain ⟨w,hw,hsw,_,hf,hρ,hR⟩ := ht (ell Q) hX
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hwQ' : (w:ℝ) ≤ Q := by linarith
  have hwQ : w ≤ Q := by exact_mod_cast hwQ'
  have hz : 1 ≤ budget S Q := one_le_mul_of_one_le_of_one_le (param_one hs)
    (one_le_pow₀ (ell_ge hQ))
  have hmax (i : ℕ) (hi : i ≤ max m p) : C * budget S Q ^ i ≤ w :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi) (by linarith : 0 ≤ C)).trans hf
  let M := C * budget S Q ^ p
  let ρ := M * S.W w
  have he : ρ + ell Q ^ 2 + 3 + r ≤ r*w := hρ
  have hρQ : ρ ≤ Q := by
    have ha := mul_le_mul_of_nonneg_left (show (w:ℝ) ≤ ell Q^(A+1) by linarith) hr.le
    linarith [sq_nonneg (ell Q)]
  have hpay : g 0 * w + M*S.B w ≤ B * ell Q ^ (A+1) := by
    have hm : M ≤ w := hmax p (le_max_right _ _)
    have hm₀ : 0 ≤ M := mul_nonneg (by linarith) (pow_nonneg (by linarith) p)
    have hh : M*S.B w ≤ M + ρ := by
      have hi : S.B w ≤ 1 + S.W w := by
        change _ ≤ 1 + S.B w ^ 2
        nlinarith [sq_nonneg (S.B w - 1)]
      unfold ρ
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hi hm₀
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (w:ℝ) ≤ ell Q^(A+1) by linarith) hB.le)
    unfold B
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (g 0)) (Nat.cast_nonneg (α := ℝ) w),
      sq_nonneg (ell Q)]
  have ha := box U hs hC hw hwQ hsw (hmax m (le_max_left _ _)) hpay
    (h 0 Q 0 (ell Q ^ 2) (hsw.trans hwQ') (one_le_pow₀ (ell_ge hQ)))
  exact combine ha (grid hl hw hQ he) (fun _ hn => every U hn hw hwQ hρQ)

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
