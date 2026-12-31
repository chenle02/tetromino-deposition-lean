/-
Le Chen. T:sh-order, P:sh-bar-order, E:sh-bar-order-I15. Book, Chapter 20. Conditional
application of I15a and I15b on the common scale from I9.
We subtract the comparison for a single starting point to cancel a common term. In this step we
follow the draft KPZ scaling for ballistic deposition directed by James Stephens, which relates it
to A conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Sh.UprightMixedAssembly.Transfer

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.MixedAssembly

open Shells.Variables (Scales)
open Cuts (eta)

universe u

/-- Cut bounds and cap for the choice made from the BAR1 outputs.
The same values can be used in the exchange estimate. -/
def exchangeData (flat : FlatMoments.{u}) (inv : UprightInverse.{u})
    (early : UprightEarly.{u}) (sharp : UprightCutCount.{u}) :
    CutData.{u} (scales flat inv).S (scales flat inv).g :=
  let h := scales flat inv
  cuts flat early sharp h.speed h.physical h.tails h.steering h.preliminary

namespace CutData

variable {S : Scales} {g : ℝ → ℝ} (x : CutData.{u} S g)

/-- Both ρ and ζ in the displayed choice of L:sh-i14. -/
def rho : ℝ := min (1/4) (x.c₁/3)

/-- The exponent a of the gap in the same pair of experiments. -/
def gap : ℝ := eta S * x.rho / 16

theorem radius : 0 < x.rho ∧ x.rho < min (1/2) (2*x.c₁/3) := by
  have hc := x.c_pos
  have hu := min_le_left ((1:ℝ)/4) (x.c₁/3)
  have hv := min_le_right ((1:ℝ)/4) (x.c₁/3)
  unfold rho
  exact ⟨lt_min (by norm_num) (by positivity),
    lt_min (by linarith only [hu]) (by linarith only [hv, hc])⟩

/-- The two upper bounds are respectively the allowed-list condition
and the late regime of the B4 estimate used in I15a. -/
theorem admissible (ph : S.Physical g) :
    x.rho ∈ Set.Ioo (0:ℝ) (1/2) ∧ 0 < x.gap ∧
      x.gap ≤ eta S / 4 ∧ x.gap ≤ eta S * x.rho / 8 := by
  have h := eta_pos ph
  have hr := x.radius.1
  have hu := x.radius.2.trans_le (min_le_left _ _)
  have hp := mul_pos h hr
  unfold gap
  exact ⟨⟨hr, hu⟩, by positivity,
    by linarith only [mul_lt_mul_of_pos_left hu h, h], by linarith only [hp]⟩

end CutData

end TetrominoDeposition.Sh.Upright.MixedAssembly

namespace TetrominoDeposition.Sh

open Upright (FlatMoments)
open Upright.Cuts (eta)
open Upright.FlatSubtraction (Determinant)
open Upright.MixedAssembly (scales exchangeData)

universe u

/-- Entry for the BAR1 tuple and any admissible determinant supplied
on its scale. The caller chooses the exponents after seeing that scale. -/
theorem uprightMixedFromInverse (z : Upright.Tilts.NearZero.{u}) (flat : FlatMoments.{u})
    (inv : UprightInverse.{u}) (early : UprightEarly.{u}) (sharp : UprightCutCount.{u})
    (ζ a : ℝ) (hz : ζ ∈ Set.Ioo (0:ℝ) (1/2)) (ha : 0 < a)
    (had : a ≤ eta (scales flat inv).S / 4) (hl : a ≤ eta (scales flat inv).S * ζ / 8)
    (det : Determinant.{u} (scales flat inv).S ζ a) : UprightMixed.{u} := by
  let h := scales flat inv
  exact uprightMixed z flat early sharp h.S h.g h.speed h.physical h.tails h.steering
    h.gradient h.preliminary ζ a hz ha had hl det

/-- At the book's parameters only the full determinant remains after
BAR1 and I12b. Its scale, exponent c₁ and cap are fixed by exchangeData. -/
theorem uprightMixedBook (z : Upright.Tilts.NearZero.{u}) (flat : FlatMoments.{u})
    (inv : UprightInverse.{u}) (early : UprightEarly.{u}) (sharp : UprightCutCount.{u})
    (det : Determinant.{u} (scales flat inv).S (exchangeData flat inv early sharp).rho
      (exchangeData flat inv early sharp).gap) : UprightMixed.{u} := by
  let x := exchangeData flat inv early sharp
  obtain ⟨hz, ha, had, hl⟩ := x.admissible (scales flat inv).physical
  exact uprightMixedFromInverse z flat inv early sharp x.rho x.gap hz ha had hl det

end TetrominoDeposition.Sh
