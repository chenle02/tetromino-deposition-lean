/-
Le Chen. Numerical bounds for the finite menu of redraws.
Use the duration estimate of Sh/Contacts/GridPolynomial and the
budget comparison in Cell/SiteRedrawNumbers.
-/
module

public import TetrominoDeposition.Sh.Contacts.GridPolynomial
public import TetrominoDeposition.Cell.SiteRedrawNumbers
public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical



open Contacts.GridRates
open Cell.FixedCount (budget)
open Cell.Competition (le_budget)

variable {p A h b lam C : ℝ} {m : ℕ} {t r R ℓ : Time}

lemma room (herr : r ≤ t) (hR : (R:ℝ) ≤ h^p) (hr : 1*h^p < (r:ℝ)) :
    t-r+R ≤ t ∧ ((t-r+R : Time):ℝ) - (t-r:Time) ≤ h^p := by
  have h : R ≤ r := NNReal.coe_le_coe.mp (by linarith only [hR,hr])
  constructor
  · exact (add_le_add_right h _).trans_eq (tsub_add_cancel_of_le herr)
  · rw [NNReal.coe_add,add_sub_cancel_left]
    exact hR

lemma menu_cost {w l : ℕ} {I : ℝ → ℝ} {ρ : ℝ}
    (hlen : Cell.Slab.Lengths I ρ lam (10^7) C h b w l)
    (hh : 0 ≤ h) (ha : 1 ≤ A) (hc : 2*C ≤ A) :
    h + 3.001*b*((l:Time):ℝ) ≤ 10^8*h ∧
    Real.exp (1.2*((l:Time):ℝ)*I b) ≤ A * Real.exp (A*h^(1-lam)) := by
  obtain ⟨_,_,_,_,_,_,_,hu,_,he⟩ := hlen
  rw [NNReal.coe_natCast]
  constructor
  · linarith only [hh,hu]
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le ha)
  have he' := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hh (1-lam))
  have h0 := mul_nonneg (zero_le_one.trans ha) (Real.rpow_nonneg hh (1-lam))
  linarith only [he,he',h0]

/-- One polynomial covers both the displacement loss and the number
of options. The ceilings count both extreme integer sites. -/
lemma menu_budget (hp : 0 ≤ p) (hh : 1 ≤ h) (ha : 1500 ≤ A) (he : 2*p ≤ A)
    (hR : (R:ℝ) ≤ h^p) (hm : (m:ℝ) ≤ 2*h^p) :
    2*⌈700*(R:ℝ)⌉₊ + 1 ≤ budget A h ∧ m*(2*⌈300*(R:ℝ)⌉₊+1) ≤ budget A h := by
  have h0 := zero_le_one.trans hh
  have h1 := Real.one_le_rpow hh hp
  have h2 : h^p ≤ (1+h)^p := Real.rpow_le_rpow h0 (by linarith) hp
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 700*(R:ℝ) by positivity)
  have hv := Nat.ceil_lt_add_one (show 0 ≤ 300*(R:ℝ) by positivity)
  constructor
  · apply le_budget (C := 1500) (e := p) h0 (by norm_num) ha (by linarith)
    push_cast
    linarith only [hR,h1,h2,hu]
  · apply le_budget (C := 1500) (e := 2*p) h0 (by norm_num) ha he
    push_cast
    have hb : 2*(⌈300*(R:ℝ)⌉₊:ℝ)+1 ≤ 750*(1+h)^p := by
      linarith only [hR,h1,h2,hv]
    have hm' : (m:ℝ) ≤ 2*(1+h)^p := by linarith only [hm,h2]
    calc
      _ ≤ (2*(1+h)^p) * (750*(1+h)^p) := by gcongr
      _ = 1500*(1+h)^(2*p) := by
        rw [two_mul p,Real.rpow_add (by linarith : 0 < 1+h)]
        ring

lemma menu_lengths (hp : 0 ≤ p) (hh : 4 ≤ h) (hl : (ℓ:ℝ) ≤ h^3)
    (hm : m = ⌈h^p⌉₊) (hr : R = h.toNNReal + (m:Time)*ℓ)
    (ha : 1500 ≤ A) (he : 2*(p+4) ≤ A) :
    0 < m ∧ h^p ≤ m ∧ (m:ℝ) ≤ 2*h^p ∧ (R:ℝ) ≤ h^(p+4) ∧
    2*⌈700*(R:ℝ)⌉₊ + 1 ≤ budget A h ∧ m*(2*⌈300*(R:ℝ)⌉₊+1) ≤ budget A h := by
  have hh₁ : 1 ≤ h := by linarith
  have hm' : h^p ≤ m ∧ (m:ℝ) ≤ 2*h^p := hm.symm ▸ ceil_bounds hp hh₁
  have hm₀ : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm'.1
  have hR : (R:ℝ) ≤ h^(p+4) := by
    rw [hr,NNReal.coe_add,Real.coe_toNNReal _ (by linarith),NNReal.coe_mul,NNReal.coe_natCast]
    exact radius hp hh hl hm'.2 hm₀.le
  refine ⟨by exact_mod_cast hm₀,hm'.1,hm'.2,hR,menu_budget (by linarith) hh₁ ha he hR ?_⟩
  exact hm'.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hh₁ (by linarith : p ≤ p+4)) zero_le_two)

end TetrominoDeposition.Sh.AnchorMoment
