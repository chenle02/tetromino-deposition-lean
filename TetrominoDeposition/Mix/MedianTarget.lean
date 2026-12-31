/-
Le Chen. Book, Chapter 14: L:power-ranges, L:power-range-tests, L:power-resample,
L:power-translate, L:power-ramp, L:power-ramp-change, E:power-singleton and L:power-median.
Statements only. Every constant and every first age comes before the space, the fraction and
the endpoint a, and none of them depends on K or ζ.
-/
module

public import TetrominoDeposition.Mix.ScaleModel
public import TetrominoDeposition.Mix.StripUnits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

section Record

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The counts and marks of a diagram as one record, on the clocks of the library. -/
def reading (ω : S) : Counts × Marks := (X.N ω, marks (X.B ω))

/-- The sticky score of duration T at the output zero, read from any record. At `reading X ω` it is
X.score 0 T u 0 ω. The drift per unit of clock time is α times the sticky drift. -/
def zeroScore (T u : ℝ) : Counts × Marks → ℝ :=
  Units.record X.d (X.α * X.drift) (X.physical T) u

/-- E:power-ranges for all maximizing paths of duration j s, with pieces of sticky length s. On
the clocks the speed is α g and the reference velocity is α ν. -/
def Ranged (a u ν C A R Z W W₀ s : ℝ) (j : ℕ) (ω : S) : Prop :=
  Units.control X.d (X.α * X.drift) (X.N ω) (marks (X.B ω)) (fun w => X.α * X.speed w)
    a u (X.α * ν) C A R Z W W₀ ((j:Time) * X.physical s) (X.physical s) j

/-- Two records of duration T agree outside the clock interval (t,t+s]. -/
def SameBeyond (T t s : Time) (x y : Counts × Marks) : Prop :=
  clipRecord 0 t x = clipRecord 0 t y ∧
    clipRecord (t+s) (T-(t+s)) x = clipRecord (t+s) (T-(t+s)) y

end Record

/-- L:power-ranges, with the last bound of L:power-range-tests on one deterministic terminal
interval. The bounds in `Ranged` hold for every maximizing path at once. -/
def UniformRanges : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let A := base H
        let R := periodRatio H
        let q := momentOrder H
        let h := powers H K ζ
        K ∈ Usable X h a q → ∀ u r : ℝ, Relevant h X.speed a u T r →
          let Z := fun t => heightScale h X.speed a u t r
          let W := fun t => widthScale h X.speed a u t r
          let π := r ^ (-q)
          ∀ s : ℝ, s ∈ Icc (T/R) (2*T) →
            (∀ t x : ℝ, 0 ≤ t →
              X.law.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc x (x + R^8 * W T) ∧
                s * X.speed u + C*A*Z s < X.score t s u z ω} ≤ R ^ (-(12000:ℝ)) * π) ∧
            ∀ ν : ℝ, (∀ w, X.speed u + ν * (w - u) ≤ X.speed w) →
              ∀ j : ℕ, 0 < j → (j:ℝ) * s ∈ Icc T (2*T) →
                ∃ F : Set S, MeasurableSet F ∧ X.law.real F ≤ R ^ (-(12000:ℝ)) * π ∧
                  ∀ ω ∉ F, Ranged X a u ν C A R (Z s) (W s) (W T) s j ω

/-- L:power-resample for any coupling on one piece, and L:power-translate, where the comparison
score lives on a product extension. -/
def UniformResample : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let A := base H
        let R := periodRatio H
        let q := momentOrder H
        let h := powers H K ζ
        K ∈ Usable X h a q → ∀ u r : ℝ, Relevant h X.speed a u T r →
          let Z := fun t => heightScale h X.speed a u t r
          let W := fun t => widthScale h X.speed a u t r
          let π := r ^ (-q)
          let F := zeroScore X T u ∘ reading X
          (∀ s : ℝ, T/R ≤ s → ∀ i j : ℕ, i < j → (j:ℝ) * s = T →
            ∀ (N' : S → Counts) (B' : S → Bits), MarkedClocks X.α X.law N' B' →
              let D' := fun ω => (N' ω, marks (B' ω))
              (∀ᵐ ω ∂X.law, SameBeyond (X.physical T) ((i:Time) * X.physical s) (X.physical s)
                (reading X ω) (D' ω)) →
              X.law.real {ω | C*A*Z s < |F ω - zeroScore X T u (D' ω)|} ≤ R ^ (-(11000:ℝ)) * π) ∧
          ∀ t s l e : ℝ, 0 ≤ t → 0 ≤ s → t + s ≤ T → T/R ≤ l → l * A^2000 ≤ T →
            e = l * A^800 → ∀ k : ℤ, |(k:ℝ)| ≤ A^300 * (⌈W l⌉₊:ℝ) →
              let G := zeroScore X T u ∘ slideRecord (X.physical t) (X.physical s) k ∘ reading X
              let Q := X.law.prod (X.law.prod X.law)
              IdentDistrib G F X.law X.law ∧
                ∃ F' : S × S × S → ℝ, IdentDistrib F' F Q X.law ∧
                  Q.real {ω | F' ω + C*A*Z e < max (F ω.1) (G ω.1)} ≤ R ^ (-(10500:ℝ)) * π

/-- L:power-ramp and L:power-ramp-change. If E:power-median fails at one level, one side, one
level and one mass serve all later comparisons. -/
def UniformRamps : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let A := base H
        let R := periodRatio H
        let q := momentOrder H
        let h := powers H K ζ
        K ∈ Usable X h a q → ∀ u : ℝ, |u| < a →
          heightScale h X.speed a u T 1 ≤ T ^ ((1:ℝ)/2 + h.δ) →
          let F := zeroScore X T u ∘ reading X
          let B := envelope h X.speed a u T
          ∀ m : ℝ, isMedian X.law F m →
            (∃ x : ℝ, 0 < x ∧ A⁻¹ < x * (X.law.real {ω | x < |F ω - m|}) ^ (1/q) / B x) →
            ∃ (c : Bool) (z r : ℝ),
              let Φ := rampTail c m z q
              let G := Φ ∘ F
              let Z := fun t => heightScale h X.speed a u t r
              let W := fun t => widthScale h X.speed a u t r
              let π := r ^ (-q)
              Relevant h X.speed a u T r ∧ rampLevel X.law F B c m z q r A C (Z T) ∧
              rampMoment X.law G z q π C (Z T) ∧
              (∀ s : ℝ, T/R ≤ s → ∀ i j : ℕ, i < j → (j:ℝ) * s = T →
                ∀ (N' : S → Counts) (B' : S → Bits), MarkedClocks X.α X.law N' B' →
                  let F' := fun ω => zeroScore X T u (N' ω, marks (B' ω))
                  (∀ᵐ ω ∂X.law, SameBeyond (X.physical T) ((i:Time) * X.physical s) (X.physical s)
                    (reading X ω) (N' ω, marks (B' ω))) →
                  changeRamp X.law F G F' (Φ ∘ F') (A^2 * Z s) R π C (Z T)) ∧
              ∀ s l e : ℝ, T/R ≤ l → s = l * A^2000 → e = l * A^800 →
                ∀ j : ℕ, 0 < j → (j:ℝ) * s = T →
                  ∀ k : ℤ, |(k:ℝ)| ≤ A^300 * (⌈W l⌉₊:ℝ) →
                    let L := fun i : ℕ => Φ ∘ zeroScore X T u ∘
                      slideRecord ((i:Time) * X.physical s) (X.physical s) k ∘ reading X
                    shiftRamp X.law G L j A π C (Z T) (Z e)

/-- The energies of the N = 100 H divisions E:power-divisions, with E:power-child-count and
E:power-singleton. It is stated on the model space, where strips of clocks can be replaced. -/
def UniformChoices : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (X : Diagram Film) (a : ℝ), X.N = frames → X.B = flags → Margin X b a →
        ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
          let A := base H
          let q := momentOrder H
          let N := 100 * H
          let j := fun d : ℕ => (2^H : ℕ) ^ (200 + 2000*d)
          let h := powers H K ζ
          K ∈ Usable X h a q → ∀ u : ℝ, |u| < a →
            heightScale h X.speed a u T 1 ≤ T ^ ((1:ℝ)/2 + h.δ) →
            let F := zeroScore X T u ∘ tape
            let B := envelope h X.speed a u T
            ∀ m : ℝ, isMedian X.law F m →
              (∃ x : ℝ, 0 < x ∧ A⁻¹ < x * (X.law.real {f | x < |F f - m|}) ^ (1/q) / B x) →
              ∃ (c : Bool) (z r : ℝ),
                let π := r ^ (-q)
                let Z := heightScale h X.speed a u T r
                let G := rampTail c m z q ∘ zeroScore X T u
                let s := fun d => X.physical T / (j d : Time)
                let E := fun d => pieceEnergy X.law tape G (s d) (j d)
                Relevant h X.speed a u T r ∧ 0 < Z ∧ 0 < π ∧
                rampLevel X.law F B c m z q r A D Z ∧ rampMoment X.law (G ∘ tape) z q π D Z ∧
                variance (G ∘ tape) X.law ≤ E 0 ∧ E N ≤ 4*D*A^4*π*Z^2 ∧
                ∀ d < N,
                  let J := childEnergy X.law tape G (s d) (s (d+1)) (j d) ((2^H : ℕ)^2000)
                  2 * E d ≤ E (d+1) + J ∧ J ≤ C * A ^ (-(10:ℝ)) * π * Z^2

/-- L:power-median, E:power-median. This is what part C uses. -/
def UniformMedian : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let h := powers H K ζ
        let q := momentOrder H
        K ∈ Usable X h a q → ∀ u : ℝ, |u| < a →
          heightScale h X.speed a u T 1 ≤ T ^ ((1:ℝ)/2 + h.δ) →
            ∀ m : ℝ, isMedian X.law (X.score 0 T u 0) m → ∀ x : ℝ, 0 < x →
              x * (X.law.real {ω | x < |X.score 0 T u 0 ω - m|}) ^ (1/q) /
                envelope h X.speed a u T x ≤ (base H)⁻¹

end TetrominoDeposition.Mix
