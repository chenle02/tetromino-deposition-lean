/-
Le Chen. IV.3. Shared fixed-cut estimate for free and paired endpoints. Book, Chapters 16
and 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Shells.Diameter.Allowance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Ramp

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Layout slab)
open Refill (cost)

universe u

/-- One offer for the whole path, plus one per decision. -/
def Scores (P : History → Prop) (f : Price) (p : History) (x : ℝ) : Prop :=
  P p ∧ ∃ r, f p.start p.finish r ∧ x = r + Anchor.pay p

def Contender (P : History → Prop) (f : Price) (b : ℝ) (p : History) : Prop :=
  ∃ x u : ℝ, Scores P f p x ∧ IsGreatest {y | ∃ q, Scores P f q y} u ∧ u-x ≤ b

/-- The ordinary subinterval cost and range at lengths at least s. -/
def RangeCost (S : Scales) (v s L : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h →
      |cost v (p.restrict a b)| ≤ L*S.B h ∧
      ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
        |(p.site c : ℝ) - p.site d| ≤ L*S.W h

variable {n : ℕ}

/-- Failure of the ordinary path estimate on the given list. -/
def Uncontrolled (S : Scales) (v a s M d : ℝ) (l : Layout n) (r : Fin n → ℝ)
    (X : AxisZ) : Prop :=
  ∃ p, Contender (slab a (s*M) X) (l.price r) (S.B s) p ∧
    ¬ RangeCost S v s (M^(Diameter.eta S d)) p

def WideAt (a T b w : ℝ) (c : Layer) (l : Layout n) (r : Fin n → ℝ) (X : AxisZ) : Prop :=
  let U := Contender (slab a T X) (l.price r) b
  ∃ p q, U p ∧ U q ∧ p.On none c ∧ q.On none c ∧ w < |(p.site c : ℝ) - q.site c|

/-- Both layouts, a deterministic layer, either face. The two constants
and the threshold in the ratio precede s, the list and the prices. -/
def FixedCut : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ d J K : ℝ, d ∈ Ioo (0:ℝ) (min S.a (1/4)) → 1 ≤ J → 1 ≤ K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let f := Cell.stored N (fun _ => full)
        let F := Prod.map f f
        ∃ C s₀ : ℝ, 0 < C ∧ S.t₀ ≤ s₀ ∧ ∀ᶠ M : ℝ in atTop,
          ∀ s : ℝ, s₀ ≤ s → ∀ (a : ℝ) (c : Layer),
            c ∈ Icc (before a) (after (a+s*M)) → IsLayer none c →
            ∀ (n : ℕ) (l : Layout n), l.fits (M^J*S.W (s*M)) (K*S.W (s*M)) →
              ∀ r : Fin n → ℝ,
                (P.prod P).real {ω | Uncontrolled S (g 0) a s M d l r (F ω)} ≤ M^(-Diameter.loss J) →
                (P.prod P).real {ω | WideAt a (s*M) (S.B s) (M^d*S.W s) c l r (F ω)} ≤
                  C*M^(-Diameter.cutExponent S d)

/-- The bin estimate at the inverse scale is internal to this implication. -/
def FixedCutFromInputs : Prop :=
  AnchorInverseScale.{u} → ConfinedGain.{u} → FixedCut.{u}

end TetrominoDeposition.Sh.Ramp
