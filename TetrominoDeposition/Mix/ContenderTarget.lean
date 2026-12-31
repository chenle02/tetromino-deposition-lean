/-
Le Chen. Statement only: L:mix-diameter (most panels of a cheap path
move little and gain little), the rest of L:mix-a52 (radii that grow like a power of log T,
and the case s = T / M for a fixed integer M) and P:mix-c3 without its separate implication,
with constants common to all fractions 0 < α ≤ 1. The power case of L:mix-a52 at a fixed
radius and L:mix-a53 are in `Mix/DiameterTarget.lean`, and the bound on all layers for a fixed
M is in `Mix/WideTarget.lean`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Mix.WideTarget
public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Mix.ProfileTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A path over m panels of length r from the age e on. It is at the site x i at the age e + i r and
has q i launches on the panel i, with either layer at each cut. -/
def panelChain (e r : ℝ) (m : ℕ) (x q : ℕ → ℤ) (ω : S) : Prop :=
  ∀ i < m, ∃ w V, Between X (e + i * r) (e + (i + 1) * r) w ∧
    pieceOn X (e + i * r) w (x (i+1)) (x i) (q i) V ω

/-- Every path over the m panels that starts within A² of a centre in F, and costs at most m A in
all, has at least m / 2 panels on which it moves at most D A² and costs at least -D A. -/
def panelsPay (e r A D : ℝ) (m : ℕ) (F : Finset ℝ) : Set S :=
  {ω | ∀ x q : ℕ → ℤ, panelChain X e r m x q ω → (∃ c ∈ F, |(x 0 : ℝ) - c| ≤ A ^ 2) →
    ∑ i ∈ Finset.range m, pathCost X r (q i) ≤ m * A →
      ∃ I ⊆ Finset.range m, (m:ℝ) ≤ 2 * I.card ∧
        ∀ i ∈ I, |(x (i+1) : ℝ) - x i| ≤ D * A ^ 2 ∧ -(D * A) ≤ pathCost X r (q i)}

end OneDiagram

/-- **L:mix-diameter**, the panels. The bound D for one panel is common to all fractions, numbers of
panels and sets of starts, so it does not grow with the radius K of the list. The range and the cost
of a near maximizer on each interval, the other half of the lemma, are L:mix-a44. -/
def UniformPanels.{v} : Prop :=
  ∃ D C t₁ : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A e : ℝ) (m : ℕ) (F : Finset ℝ),
      t₁ ≤ r → IsScale X r A → 0 ≤ e →
        X.law.real (panelsPay X e r A D m F)ᶜ ≤ C * F.card * Real.exp (-m)

/-- **L:mix-a52**, power case, with pairs in the radius (log 2T)^k A_T². The exponent c depends on κ
only: it comes before the power p of the free starts and before k. The conclusions are those of
`UniformDiameter`, which follows from this statement. -/
def UniformWideDiameter.{v} : Prop :=
  ∀ κ ∈ Ioo (0:ℝ) (1/2), ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ) (k : ℕ), 1 ≤ p →
    ∃ C T₀ : ℝ, 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T A As a : ℝ), T₀ ≤ T →
        IsScale X T A → IsScale X (T ^ (1-κ)) As →
          ∀ (m : ℕ) (l : Diameter.Layout m), l.fits (T ^ p) (Real.log (2 * T) ^ k * A ^ 2) →
            Diameter.Uniform (filmLaw X) (C * T ^ (-c))
              (Diameter.Hits a (T / X.α) (As / X.d) l) ∧
            Diameter.Uniform (filmLaw X) (C * T ^ (-c))
              (Diameter.Wide a (T / X.α) (As / X.d) (T ^ (-c) * A ^ 2) l)

/-- **L:mix-a52**, case s = T / M with a fixed integer M, for lists of pairs. The maximum falls into
a given interval of length A_s, and two contenders at tolerance A_s are more than M^d A_s² apart at
one prescribed layer, each with probability at most C M^(-c). The exponent c depends on d only, the
constant C and the first M also on K, and the first age on M as well. -/
def UniformPairCut.{v} : Prop :=
  ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1/4 ∧ ∀ d ∈ Ioo (0:ℝ) d₀, ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K →
    ∃ (C : ℝ) (M₀ : ℕ), 1 ≤ C ∧ 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T A As a : ℝ), T₀ ≤ T →
        IsScale X T A → IsScale X (T / M) As →
          ∀ (m : ℕ) (ends : Fin m → ℤ × ℤ), (Diameter.Layout.pairs ends).fits 0 (K * A ^ 2) →
            Diameter.Uniform (filmLaw X) (C * (M:ℝ) ^ (-c))
              (Diameter.Hits a (T / X.α) (As / X.d) (.pairs ends)) ∧
            ∀ b ∈ Icc (before a) (after (a + T / X.α)), IsLayer none b →
              Diameter.Uniform (filmLaw X) (C * (M:ℝ) ^ (-c))
                (Diameter.WideAt a (T / X.α) (As / X.d) ((M:ℝ) ^ d * As ^ 2) b (.pairs ends))

/-- **P:mix-c3** without its separate implication. Each statement has its constants before the
fraction, so finitely many first ages have a common one. -/
def CostsAndGains.{v} : Prop :=
  (UniformScale.{v} ∧ UniformPowerRatio.{v}) ∧
  (UniformMotion.{v} ∧ UniformMotionMoments.{v} ∧ UniformStripLoss.{v}) ∧
  (UniformCostPieces.{v} ∧ UniformJoins.{v} ∧ UniformCosts.{v} ∧ UniformSupportLines.{v} ∧
    UniformOrdinary.{v}) ∧
  (UniformRepeat.{v} ∧ UniformReturnGain.{v} ∧ UniformBoxGain.{v} ∧ UniformBoxLoss.{v}) ∧
  (UniformPanels.{v} ∧ UniformWideDiameter.{v} ∧ UniformPairCut.{v} ∧ UniformWide.{v}) ∧
  UniformLoss.{v}

/-- L:mix-diameter from the cost of the displacements (E:mix-44) and the tail E:mix-10. -/
def PanelSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformCostPieces.{v} →
    UniformPanels.{v}

/-- L:mix-a52 from L:mix-diameter, L:mix-a44 and the gain of L:mix-a46. Association is proved. -/
def ContenderSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformOrdinary.{v} → UniformPanels.{v} →
    UniformBoxGain.{v} →
      UniformWideDiameter.{v} ∧ UniformPairCut.{v} ∧ UniformWide.{v}

/-- L:mix-a53 from E:mix-10, E:mix-13 and the oscillation E:mix-9 of the flat score. -/
def LossSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformFlatOscillation.{v} →
    UniformDisplacement.{v} → UniformDeviation.{v} → UniformLoss.{v}

end TetrominoDeposition.Mix
