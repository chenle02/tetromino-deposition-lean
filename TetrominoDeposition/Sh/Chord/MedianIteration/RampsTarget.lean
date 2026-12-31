/-
Le Chen. P:sh-chord A4a. Median ramps and the energy of single children. Book, Chapters 14 and
20. Statements for marked jars, following the three named one-cell interfaces.
-/
module

public import TetrominoDeposition.Sh.RangesTarget
public import TetrominoDeposition.Cell.ClipTranslationsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

/-- One side and level under failure of the median bound. The parameter m₀
centres the tilt interval and m is the median. The same choice works for
all replacements, lengths, and whole-parent translations. -/
def MarkMedianRamps.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (J : Ω → Marks), Inputs μ P N J →
      ∀ m₀ : ℝ, let v := centred (velocity P N J) m₀
      ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ markUsable P N J m₀ h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let D := fun ω => (N ω,J ω)
              let F := recordScore T (m₀+u) ∘ D
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian P F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(P.real {ω | x < |F ω-m|})^(1/q)/B x) →
                ∃ (b : Bool) (z r : ℝ),
                  let Φ := rampTail b m z q
                  let G := Φ ∘ F
                  let S := fun t => heightScale h v a u t r
                  let W := fun t => widthScale h v a u t r
                  let π := r^(-q)
                  Relevant h v a u T r ∧ rampLevel P F B b m z q r A C (S T) ∧
                  rampMoment P G z q π C (S T) ∧
                  (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
                    let t := (i:Time)*s
                    ∀ (N' : Ω → Counts) (J' : Ω → Marks), Inputs μ P N' J' →
                      let D' := fun ω => (N' ω,J' ω)
                      let F' := recordScore T (m₀+u) ∘ D'
                      (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
                        clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) →
                      changeRamp P F G F' (Φ ∘ F') (A^2*S s) R π C (S T)) ∧
                  ∀ s l d : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
                    (d:ℝ) = (l:ℝ)*A^800 → ∀ j : ℕ, 0 < j → (j:Time)*s = T →
                    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
                      let L := fun i : ℕ => Φ ∘ recordScore T (m₀+u) ∘ slideRecord ((i:Time)*s) s k ∘ D
                      shiftRamp P G L j A π C (S T) (S d)

/-- The variance decomposition, including the pairing for every child.
Here w denotes the actual tilt. No speed assumption is used. -/
def MarkChildCount.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], ∀ (Ω : Type w) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (J : Ω → Marks),
    Inputs μ P N J →
    ∀ T : Time, 0 < T → ∀ (w : ℝ) (Φ : ℝ → ℝ), Measurable Φ →
      let D := fun ω => (N ω,J ω)
      let G := Φ ∘ recordScore T w
      MemLp (G ∘ D) 2 P →
      ∀ (s : Time) (j : ℕ), 0 < j → (j:Time)*s = T →
        let R := pieceEnergy P D G
        variance (G ∘ D) P ≤ R s j ∧
        2*R s j = (∑ i ∈ Finset.range j, freshEnergy P D G ((i:Time)*s) s) ∧
        (∀ (l : Time) (n : ℕ), 0 < n → (n:Time)*l = s →
          2*R s j ≤ R l (j*n)+childEnergy P D G s l j n ∧
          ∀ i < j, ∀ k < n,
            let U := childEffect P D G ((i:Time)*s) s ((k:Time)*l) l
            MemLp U 2 P ∧ (∫ ω, U ω^2 ∂P) = (∫ ω, G (D ω)*U ω ∂P)) ∧
        ∀ C π A Y S : ℝ, 0 ≤ C → 0 ≤ π → 0 ≤ Y →
          Y ≤ 2*Real.sqrt ((s:ℝ)/T)*S →
          (∀ i < j, freshEnergy P D G ((i:Time)*s) s ≤ C*π*(A^2*Y)^2) →
          R s j ≤ (j:ℝ)*C*π*(A^2*Y)^2 ∧
            (j:ℝ)*C*π*(A^2*Y)^2 ≤ 4*C*A^4*π*S^2

/-- For one division, clip each child, average over translations and
restrict to the parent flag. The constant is uniform over the mark law. -/
def MarkClipTranslations.{w} : Prop :=
  ∀ D₀ : ℝ, 1 ≤ D₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (Ω : Type w) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (J : Ω → Marks),
      Inputs μ P N J →
      ∀ (T s l : Time) (j n : ℕ), 0 < T → 0 < j → 0 < n →
        (j:Time)*s = T → (n:Time)*l = s →
        ∀ (b : Bool) (w m z q A R π S B H : ℝ) (W L : ℕ),
          0 < z → 8 ≤ q → 1 ≤ A → (j:ℝ)*n ≤ R → 0 < π → 0 < S →
          0 < B → B ≤ 2*S → (j:ℝ)*n*B^2 ≤ 4*A^4*S^2 → H < z/q →
          let D := fun ω => (N ω,J ω)
          let F := recordScore T w
          let G := rampTail b m z q ∘ F
          let X := G ∘ D
          let Q := P.prod P
          let t := fun i : ℕ => (i:Time)*s
          let h := fun k : ℕ => (k:Time)*l
          let Y := fun i : ℕ => fun a : ℤ => G ∘ slideRecord (t i) s (a*(W:ℤ)) ∘ D
          rampMoment P X z q π D₀ S →
          sideMass P (F ∘ D) b m ((1-2/q)*z) ≤ D₀*π →
          (∀ i < j, Q.real {p | H < |replacementDiff D F (t i) s p|} ≤ R^(-(10000:ℝ))*π) →
          (∀ i < j, ∀ k < n,
            excessMoments Q (replacementDiff D G (t i+h k) l) B R π D₀ S ∧
            freshEnergy P D G (t i+h k) l ≤ D₀*π*B^2) →
          (∀ a ∈ shifts L, (∑ i ∈ Finset.range j, ∫ ω, (X ω-Y i a ω)^2 ∂P) ≤
            D₀*A^(-(590:ℝ))*S^2*π) →
          let U := fun i k => childEffect P D G (t i) s (h k) l
          let Z := fun i k => clippedChild P D G (t i) s (h k) l B
          let V := fun i k => averageSlide (Z i k) (t i+h k) l W L ∘ D
          let I := fun i => parentTest P D F b m z q (t i) s ∘ D
          (∀ i < j, ∀ k < n,
            let Z' := Z i k ∘ D
            MemLp Z' 2 P ∧ MemLp (V i k) 2 P ∧
            (∀ᵐ ω ∂P, |Z' ω| ≤ 2*B ∧ |V i k ω| ≤ 2*B) ∧
            (∫ ω, (U i k ω-Z' ω)^2 ∂P) ≤ C*R^(-(8000:ℝ))*S^2*π ∧
            (∫ ω, Z' ω^2 ∂P) ≤ (∫ ω, U i k ω^2 ∂P) ∧
            (∫ ω, U i k ω^2 ∂P) ≤ C*π*B^2) ∧
          across j n (fun i k => |pairing P X (U i k)-pairing P X (Z i k ∘ D)|) ≤
            C*R^(-(3999:ℝ))*S^2*π ∧
          (∀ a ∈ shifts L,
            across j n (fun i k => |pairing P (X-Y i a) (Z i k ∘ D)|) ≤
              C*A^(-(290:ℝ))*S^2*π ∧
            ∀ i < j, ∀ k < n, pairing P (Y i a) (Z i k ∘ D) =
              pairing P X (Z i k ∘ slideRecord (t i+h k) l (-(a*(W:ℤ))) ∘ D)) ∧
          across j n (fun i k => |pairing P X (Z i k ∘ D)-pairing P X (V i k)|) ≤
            C*A^(-(290:ℝ))*S^2*π ∧
          (∀ i < j, (∫ ω, I i ω ∂P) ≤ C*π ∧
            P.real {ω | X ω ≠ 0 ∧ I i ω = 0} +
            P.real {ω | I i ω = 1 ∧ fromMedian b m (F (D ω)) ≤ (1-3/q)*z} ≤
              C*R^(-(10000:ℝ))*π) ∧
          across j n (fun i k => |pairing P X (V i k)-pairing P X (I i * V i k)|) ≤
            C*R^(-(4999:ℝ))*S^2*π

/-- The first part of step 4 of P:sh-chord. -/
def MarkRamps.{w} : Prop :=
  MarkMedianRamps.{w} ∧ MarkChildCount.{w} ∧ MarkClipTranslations.{w}

end TetrominoDeposition.Sh.Link
