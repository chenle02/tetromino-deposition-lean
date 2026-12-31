/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Bulk (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofRange

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {d : Data} {o : Cut} {ρ ζ : ℝ}

lemma room (hr : 0 < ρ) (hρ : ρ < 1/2) :
    ∀ᶠ n : ℝ in atTop, ∀ T : ℝ, n ≤ T → ∀ o ∈ bulk n T ρ, ∀ j ∈ scales ρ n,
      60*radius j ≤ o.1 ∧ 60*radius j ≤ T-o.1 := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop
    (show 0 < ρ/8 by positivity)).eventually_ge_atTop 120] with n hn hk
  intro T ht o ho j hj
  have hn' := zero_lt_one.trans_le hn
  have hm := ((Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4) (by linarith)
    (by linarith) hn j).mp hj).2
  have hp : 0 < radius j := by unfold radius; positivity
  have h : 120*radius j ≤ n^(1-ρ/8) := by
    calc _ ≤ n^(ρ/8)*n^(1-ρ/4) := by gcongr
         _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
  have hl := Real.rpow_le_self_of_one_le hn (show 1-ρ/8 ≤ 1 by linarith)
  constructor <;> linarith [ho.1,ho.2.1]

lemma translated (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) (hn : 2 ≤ d.n)
    (ho : o ∈ bulk d.n d.H ρ)
    (hs : ∀ J : Bool, ∀ i, |((group d J).site i : ℝ)| ≤ (d.H : ℝ)^2) :
    ∀ J : Bool, ∀ i, |((group d J).site i : ℝ)-o.2| ≤ d.n^(6 : ℝ) := by
  intro J i
  have hn' := hd.1.1
  have hT : (d.H : ℝ) ≤ d.n^(2:ℕ) := by
    rw [hd.2.1.1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)
  have hT' : (d.H : ℝ)^2 ≤ d.n^(4 : ℝ) := by
    rw [Real.rpow_ofNat,show (4:ℕ) = 2*2 by decide,pow_mul]
    gcongr
  calc _ ≤ |((group d J).site i : ℝ)| + |(o.2 : ℝ)| := abs_sub _ _
       _ ≤ d.n^(4 : ℝ) + d.n^(4 : ℝ) := add_le_add ((hs J i).trans hT') ho.2.2
       _ ≤ _ := by
         have hn₀ := zero_lt_one.trans_le hn'
         rw [← two_mul,show (6:ℝ) = 2+4 by norm_num,Real.rpow_add hn₀,Real.rpow_two]
         exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end TetrominoDeposition.Sh.Upright.Refill.First
