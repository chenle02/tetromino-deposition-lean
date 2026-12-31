/-
Le Chen. T:sh-order, I13e–g. D1. Choice of the logarithmic parameter and the failure
budget. Book, Chapter 20. Adapts Sh.AnchorCrossings.Allowance.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Choices
public import TetrominoDeposition.Shells.Lines.Counted
public import TetrominoDeposition.Shells.Diameter.GridCover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

namespace Panels

def countFactor (D d : ℝ) := 6*(D/d+2)

def loadFactor (D d C η : ℝ) := 2*((4+8*countFactor D d)*C)/η

variable {D d C η : ℝ} {p : Panels} {c M δ : ℝ}

lemma load_pos (hD : 2 ≤ D) (hd : 0 < d) (hC : 1 ≤ C) (hη : 0 < η) :
    0 < loadFactor D d C η := by
  have := zero_lt_one.trans_le hC
  have : 0 < D := by linarith
  unfold loadFactor countFactor
  positivity

def maxBoxes (D d : ℝ) (K : ℕ) : ℕ := K*((Diameter.grid (D*K/d+2)).card*2)

lemma Fit.card (f : p.Fit c M δ) : Fintype.card p.Idx ≤ maxBoxes p.D p.d p.K := by
  have h : Fintype.card p.Idx = p.K*(p.grid.card*2) := by simp [Idx]
  rw [h]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card f.grid_sub))

lemma Fit.count (f : p.Fit c M δ) :
    (Fintype.card p.Idx : ℝ) ≤ countFactor p.D p.d * p.K^2 := by
  have hd := f.hd
  have hD : 0 < p.D := by linarith [f.hD]
  have hk : (1:ℝ) ≤ p.K := by exact_mod_cast f.hK
  have hl : 1 ≤ p.D*p.K/p.d+2 := by
    have : 0 ≤ p.D*p.K/p.d := by positivity
    linarith
  apply (Nat.cast_le.mpr f.card).trans
  rw [maxBoxes,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hx := Diameter.grid_card hl
  have hy : p.D*p.K/p.d+2 ≤ (p.D/p.d+2)*p.K := by
    rw [add_mul,div_mul_eq_mul_div]; linarith
  unfold countFactor
  linarith only [mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) (Nat.cast_nonneg p.K)]

lemma Fit.allowance (f : p.Fit c M δ) (hC : 1 ≤ C) (hη : 0 < η)
    (l : ℕ) (hl : l ≤ 4) :
    let u := Lines.load (loadFactor p.D p.d C η) p.K
    let r := C*Real.exp (-u)
    l * ((p.K:ℝ)^2 * r + Fintype.card p.Idx * r) +
      Fintype.card p.Idx * (l * r) ≤ η/2 := by
  intro u r
  have hl' : (l:ℝ) ≤ 4 := by exact_mod_cast hl
  have hc := zero_lt_one.trans_le hC
  have hr : 0 < r := mul_pos hc (Real.exp_pos _)
  have hk : (1:ℝ) ≤ p.K := by exact_mod_cast f.hK
  have hd := f.hd
  have hD : 0 < p.D := by linarith [f.hD]
  have hb : 0 < countFactor p.D p.d := by unfold countFactor; positivity
  let b := loadFactor p.D p.d C η
  have hb' : 0 < b := load_pos f.hD hd hC hη
  have h₂ : (p.K:ℝ)^2 ≤ p.K^3 := pow_le_pow_right₀ hk (by decide)
  have hu : b*p.K^2 ≤ Real.exp u := by
    have hp : 0 < b*p.K^2 := by have : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK; positivity
    exact (Real.log_le_iff_le_exp hp).mp
      (Lines.load_ge hp (mul_le_mul_of_nonneg_left h₂ hb'.le))
  have hu' : 2*((4+8*countFactor p.D p.d)*C)*p.K^2 ≤ Real.exp u * η := by
    unfold b loadFactor at hu
    rwa [div_mul_eq_mul_div,div_le_iff₀ hη] at hu
  calc
    _ ≤ 4 * ((p.K:ℝ)^2 * r + (countFactor p.D p.d * p.K^2) * r) +
          (countFactor p.D p.d * p.K^2) * (4*r) := by
        have := f.count
        gcongr
    _ ≤ η/2 := by
        unfold r
        rw [Real.exp_neg]
        have hev := Real.exp_pos u
        field_simp
        linarith only [hu']

lemma choose_log {F : ℕ → ℝ} (h : Lines.LogBound F) (A : ℝ) :
    ∃ M : ℝ, 5 ≤ M ∧ A ≤ M ∧ ∀ᶠ K : ℕ in atTop,
      F K ≤ M*Real.log (2*K:ℝ)^M := by
  obtain ⟨m,T,hT,h⟩ := h
  let M : ℝ := max (max 5 A) (max (T*2^m) m)
  have h₀ : 5 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : T*2^m ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (m:ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,h₀,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with K hk he
  have hp := (Real.exp_pos 1).trans_le he
  have hx : 1 ≤ Real.log (2*K:ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  apply (h K hk).trans
  calc
    _ ≤ T * (2*Real.log (2*K:ℝ))^m := by gcongr; linarith
    _ = T*2^m * Real.log (2*K:ℝ)^(m:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_le hx h₂)
      (Real.rpow_nonneg (by linarith) _) (by linarith)

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
