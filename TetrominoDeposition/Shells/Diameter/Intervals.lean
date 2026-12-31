/-
Le Chen. Range and cost control from the earlier ordinary interval lemma. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Lists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- All subintervals of the tested path, including either layer
of any internal launch. The range uses every pair of layers. -/
def RangeCost (S : Scales) (v s L : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h →
      |(p.restrict a b).cost v| ≤ L*S.B h ∧
      ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
        |(p.site c : ℝ) - p.site d| ≤ L*S.W h

/-- Restrict the ordinary interval lemma to a fixed list over the full
duration and slack b(s). In the pair case use displacement at most
2 K W_T and start radius K W_T. D is the start radius in the free case.
The constants may absorb the enlargement from D to D+K. -/
def Ordinary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (C : ℝ) (k n : ℕ), 1 ≤ C ∧
    ∀ a T s D y : ℝ, S.t₀ ≤ s → s ≤ T → 1 ≤ D → 1 ≤ y →
      let L := y + Real.log (2+T/s) + Real.log (2+D+K)
      C*L^n ≤ s →
      ∀ m : ℕ, ∀ l : Layout m, l.fits (D*S.W T) (K*S.W T) →
      ∀ r : Fin m → ℝ,
        P.real {ω | ∃ p : History, Contender (slab a T (f ω)) (l.price r) (S.B s) p ∧
          ¬ RangeCost S v s (C*L^k) p} ≤ C*Real.exp (-y)

end TetrominoDeposition.Shells.Diameter
