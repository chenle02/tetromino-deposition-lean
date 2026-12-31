/-
Le Chen. P:sh-chord, one strict chord, step 3: ranges, replacements and translations, for the
marks of a jar and a tilt centred at m. Statement only. Book, Chapter 20, for
L:power-range-tests, L:power-ranges, L:power-resample and L:power-translate (Chapter 14).
For the single cell: `Cell.PartitionRanges` and `Cell.ResampleAndTranslate`. Physical units.
-/
module

public import TetrominoDeposition.Sh.TrackTarget
public import TetrominoDeposition.Cell.ResampleAndTranslateTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- Relative positions of the piece from x to y with the weight k, for every way to split it at
a time in [a,b]. One step of a route moves by at most four sites, so the enlargement by four
includes both positions at a jump. -/
def markPositions (n : Counts) (b : Marks) (L : Time) (ν : ℝ) (s t : Time) (x y k : ℤ) : Set ℝ :=
  {p | ∃ r ∈ Icc s t, ∃ z : ℤ, ∃ i ∈ weightsAt n b s r x z,
    ∃ j ∈ weightsAt n b r t z y, k = i+j ∧ |p - relativeSite L ν r z| ≤ 4}

/-- `Cell.Chord.partitionControl` at the tilt m + u, for the centred speed v. -/
def markControl (n : Counts) (b : Marks) (v : ℝ → ℝ) (m a u ν C A R S W W₀ : ℝ) (L s : Time)
    (j : ℕ) : Prop :=
  ∀ x k : ℕ → ℤ, optimalPieces n b (m+u) L s j x k →
    ∃ d : ℕ → ℝ,
      (∑ i ∈ Finset.range j, (1+d i/W)) ≤ C*A*j ∧
      ∀ i < j,
        let Z := markPositions n b L ν ((i:Time)*s) (((i+1:ℕ):Time)*s) (x i) (x (i+1)) (k i)
        let I := tiltLoss v a s ((x i:ℝ)-x (i+1)) u
        0 ≤ d i ∧
        (∀ p ∈ Z, |p| ≤ R^4*W₀) ∧ (∀ p ∈ Z, ∀ q ∈ Z, |p-q| ≤ d i) ∧
        I ≤ R^4*S ∧
        piecePay (m+u) (x i) (x (i+1)) (k i) ≤ (s:ℝ)*v u-I+C*A*S

/-- L:power-range-tests and L:power-ranges for a jar: `Cell.PartitionRanges`. -/
def MarkRanges.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ m : ℝ, let v := centred (velocity P N B) m
      ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ T : ℝ in atTop, ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ markUsable P N B m h a q →
            ∀ u r : ℝ, Relevant h v a u T r →
              let S := fun t => heightScale h v a u t r
              let W := fun t => widthScale h v a u t r
              let π := r^(-q)
              ∀ s : Time, (s:ℝ) ∈ Icc (T/R) (2*T) →
                (∀ t : Time, ∀ X : ℝ,
                  P.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*W T) ∧
                    (s:ℝ)*v u+C*A*S s <
                      lineScore (N ω) (B ω) z ⟨(t,t+s),le_self_add⟩ .output (m+u)}
                    ≤ R^(-(12000:ℝ))*π) ∧
                ∀ ν : ℝ, (∀ w : ℝ, v u+ν*(w-u) ≤ v w) →
                  ∀ j : ℕ, 0 < j →
                    let L : Time := (j:Time)*s
                    (L:ℝ) ∈ Icc T (2*T) →
                    ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ R^(-(12000:ℝ))*π ∧
                      ∀ ω ∉ F, markControl (N ω) (B ω) v m a u ν
                        C A R (S s) (W s) (W T) L s j

/-- L:power-resample and L:power-translate for a jar: `Cell.ResampleAndTranslate`. The marked
anchors in the time interval are replaced, or translated, together. -/
def MarkReplace.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ m : ℝ, let v := centred (velocity P N B) m
      ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ markUsable P N B m h a q →
            ∀ u r : ℝ, Relevant h v a u T r →
              let S := fun t => heightScale h v a u t r
              let W := fun t => widthScale h v a u t r
              let π := r^(-q)
              let D := fun ω => (N ω,B ω)
              let F := recordScore T (m+u) ∘ D
              (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
                let t := (i:Time)*s
                ∀ (N' : Ω → Counts) (B' : Ω → Marks), Inputs μ P N' B' →
                  let D' := fun ω => (N' ω,B' ω)
                  (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
                    clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) →
                  P.real {ω | C*A*S s < |F ω-recordScore T (m+u) (D' ω)|} ≤
                    R^(-(11000:ℝ))*π) ∧
              ∀ t s b d : Time, t+s ≤ T → (T:ℝ)/R ≤ (b:ℝ) →
                (b:ℝ)*A^2000 ≤ (T:ℝ) → (d:ℝ) = (b:ℝ)*A^800 →
                ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W b⌉₊:ℝ) →
                  let G := recordScore T (m+u) ∘ slideRecord t s k ∘ D
                  let Q := P.prod (P.prod P)
                  IdentDistrib G F P P ∧
                    ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
                      Q.real {ω | F' ω+C*A*S d < max (F ω.1) (G ω.1)} ≤
                        R^(-(10500:ℝ))*π

/-- **Step 3.** -/
def RangesForJar.{w} : Prop := MarkRanges.{w} ∧ MarkReplace.{w}

end TetrominoDeposition.Sh.Link
