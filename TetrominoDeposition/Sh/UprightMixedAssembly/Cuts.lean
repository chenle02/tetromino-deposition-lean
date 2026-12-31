/-
Le Chen. P:sh-bar-exchange and L:sh-i13, Chapter 20. One bound for the full price and one cap
for truncation, the positive cuts and the later comparisons.
-/
module

public import TetrominoDeposition.Sh.UprightMixedAssembly.Paths
public import TetrominoDeposition.Sh.UprightFamilyProof
public import TetrominoDeposition.Sh.UprightIntegralsProof
public import TetrominoDeposition.Sh.UprightWitness
public import TetrominoDeposition.Sh.UprightGradients
public import TetrominoDeposition.Sh.UprightMassProof
public import TetrominoDeposition.Sh.UprightWindowsProof
public import TetrominoDeposition.Sh.UprightPositiveCutsProof
public import TetrominoDeposition.Sh.UprightRefillProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.MixedAssembly

open Shells.Variables (Scales)
open Cuts (eta GradientBound MassBound)

universe u

/-- Strict upper power of I10b leaves room in both bounds on the gap. -/
theorem eta_pos {S : Scales} {g : ℝ → ℝ} (ph : S.Physical g) : 0 < eta S :=
  lt_min ph.a_pos (by linarith only [ph.b_lt])

/-- The quantitative conclusions available before matching. The indices
keep the speed and physical scale fixed. The cap is chosen independently
of the radii and the pair of experiments. -/
structure CutData (S : Scales) (g : ℝ → ℝ) where
  path : PathData.{u} S g
  units : PriceUnits
  comparison : Windows.Comparison
  sizes : Cuts.SizeTails.{u} S
  C₅ : ℝ
  P₅ : ℝ
  C_ge : 1 ≤ C₅
  P_pos : 0 < P₅
  gradient : GradientBound.{u} S 4 (1/4) C₅ P₅
  mass : MassBound.{u} S 4 (1/4) P₅
  family : Cuts.FamilyMass.{u} S
  c₁ : ℝ
  c_pos : 0 < c₁
  free : Refill.FreeDiameter.{u} S c₁
  b₀ : ℝ
  cap_gt : P₅ < b₀
  cap : Refill.CapBound.{u} S b₀

/-- I12b supplies both types of count at the same scale. Use the
threshold Cmin itself in I12c and retain its P₅ through I12d. -/
def cuts (flat : FlatMoments.{u}) (early : UprightEarly.{u}) (sharp : UprightCutCount.{u})
    {S : Scales} {g : ℝ → ℝ} (speed : Upright.Speed.{u} g)
    (ph : S.Physical g) (tails : FixedTails.{u} (g 0) S.B) (steer : Steering.{u} (g 0) S.B)
    (prelim : Preliminary.{u} S.B) : CutData.{u} S g :=
  Classical.choice (by
    have p := uprightPaths.{u}
    have units := (uprightFamilyLaws.{u}).priceUnits
    have data := paths flat speed ph tails steer prelim
    have readers := early.pairs p
    obtain ⟨sizes, crude⟩ := early.sizes p S g ph
    obtain ⟨small, fe⟩ := early.early p S g ph data.intervals
    have count := sharp.sharp p S g ph speed.2.2.1 data.intervals data.swaps data.count
      readers sizes crude small
    obtain ⟨strict, priceCap, witness⟩ := uprightWitness p units
    have all := uprightGradients.simultaneous p strict priceCap witness S g ph data.intervals sizes
    obtain ⟨C₅, hC, power⟩ := all 4 (1/4) (by norm_num) (by norm_num)
    obtain ⟨P₅, hP, grad⟩ := power C₅ le_rfl
    have mass := uprightMass.bounds p units uprightIntegrals.meeting strict priceCap
      S g ph data.common readers sizes count small 4 (1/4) C₅ P₅ (by norm_num) (by norm_num) hC hP grad
    have fam := uprightMass.family units uprightFamilyLaws.laws S (eta_pos ph) fe
      (sharp.family S readers count) (uprightGradients.family units priceCap S) mass.late
    obtain ⟨c₁, hc, free⟩ := uprightPositiveCuts.exponent S data.diameter
    obtain ⟨b₀, hb, cap⟩ := mass.truncate
    exact ⟨⟨data, units, uprightWindows p units, sizes, C₅, P₅, hC, hP, grad, mass, fam,
      c₁, hc, free, b₀, hb, cap⟩⟩)

namespace CutData

variable {S : Scales} {g : ℝ → ℝ} (x : CutData.{u} S g)

/-- R1 at every admissible pair of radii exponents. -/
theorem positive (ph : S.Physical g) (ρ ζ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < min (1/2) (2*x.c₁/3)) (hζ : 0 < ζ) (hζ' : ζ ≤ ρ) :
    Refill.Positive.{u} S ρ ζ x.b₀ :=
  uprightPositiveCuts.positive uprightPaths x.units S g ph x.path.swaps x.sizes
    x.C₅ x.P₅ x.C_ge x.P_pos x.gradient x.mass x.c₁ x.c_pos x.free x.b₀ x.cap_gt x.cap
    ρ ζ hρ hρ' hζ hζ'

/-- The R2–R4 estimates for those same positive cuts. These provide
the refill input to later work on matching. -/
theorem meetings (ph : S.Physical g) (hg : 0 ≤ g 0) (ρ ζ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < min (1/2) (2*x.c₁/3)) (hζ : 0 < ζ) (hζ' : ζ ≤ ρ) :
    Refill.Meetings.{u} S ρ ζ x.b₀ := by
  have p := uprightPaths.{u}
  have hb := x.P_pos.trans x.cap_gt
  have hr : ρ ∈ Set.Ioo (0:ℝ) (1/2) := ⟨hρ, hρ'.trans_le (min_le_left _ _)⟩
  have reg := uprightRefill.regular p S g ph hg x.path.swaps ρ ζ x.b₀ hr hζ hζ' hb
  have repl := uprightRefill.replace p S g ph hg ρ ζ x.b₀ hr hζ hζ' hb
  exact uprightRefill.meetings p S g ph hg x.path.count x.path.inside ρ ζ x.b₀ hr hζ hζ' hb
    (x.positive ph ρ ζ hρ hρ' hζ hζ') reg repl

end CutData

end TetrominoDeposition.Sh.Upright.MixedAssembly
