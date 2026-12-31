/-
Le Chen. Book, Chapter 14: L:power-centre, L:power-join-deficit and the first part of the
proof of P:power-chord. Statements only. Every constant and every first age comes before the
space, the fraction and the endpoint a, and none of them depends on K or ζ.
-/
module

public import TetrominoDeposition.Mix.ScaleModel
public import TetrominoDeposition.Cell.ClockFilm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Cell.Chord

universe v

/-- L:power-centre, E:power-mean-tail. The first bound is the fourth norm, the second is the
size of the centred score relative to the envelope. -/
def UniformMeanTail : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let h := powers H K ζ
        let q := momentOrder H
        K ∈ Usable X h a q → ∀ u : ℝ, |u| < a →
          let F := fun ω => X.score 0 T u 0 ω - X.mean T u
          MemLp F 4 X.law ∧
          (eLpNorm F 4 X.law).toReal ≤ C * (base H)⁻¹ * heightScale h X.speed a u T 1 ∧
          ∀ x : ℝ, 0 < x → x * (X.law.real {ω | x < |F ω|}) ^ (1/q) /
            envelope h X.speed a u T x ≤ C * base H ^ (-1 + h.ε)

/-- The grid of Step 2 of L:power-join-deficit. Every junction x has a grid site y_i at a
typical displacement over a duration ηT, with an index of the stated size, and the pair is
joined with an error k S. C does not depend on η or H. -/
def UniformGrid : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
        ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          let q := momentOrder H
          K ∈ Usable X h a q →
          ∀ u ν : ℝ, Relevant h X.speed a u T 1 → (∀ w, X.speed u + ν * (w - u) ≤ X.speed w) →
            let s := η * T
            let Z := heightScale h X.speed a u s 1
            let W := fun t => widthScale h X.speed a u t 1
            ∃ z : ℤ, let y := fun j : ℤ => z + j * ⌈W s / 4⌉
              ∀ x : ℤ, ∃ i : ℤ,
                |(i:ℝ)| ≤ C / η * (1 + |(x:ℝ) - ν * T| / W T) ∧
                tiltLoss X.speed a s ((x:ℝ) - y i) u ≤ Z ∧
                ∀ k : ℝ, 1 ≤ k → k ≤ T ^ (3/1000 : ℝ) →
                  let E := unjoined X 0 s x (y i)
                    (bestValue X.speed a s ((x:ℝ) - y i) - C * (k * Z))
                  NullMeasurableSet E X.law ∧
                    X.law.real E ≤ C * (C * k ^ (-1 + h.ε)) ^ q + T ^ (-10 * q)

/-- E:power-junction. One integrable error U serves every maximizing split. In the book the
first piece has duration d = T - ηT. The bound holds from age one on. -/
def UniformJunction : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a K ζ : ℝ), 0 < ζ → ζ ≤ 1 →
      let h := powers H K ζ
      K ∈ Usable X h a (momentOrder H) →
      ∀ u ν : ℝ, |u| < a → (∀ w, X.speed u + ν * (w - u) ≤ X.speed w) →
        ∀ T d : ℝ, 1 ≤ T → 0 ≤ d → d ≤ T →
          let Z := heightScale h X.speed a u T 1
          let W := widthScale h X.speed a u T 1
          IdentDistrib (X.score d T u 0) (X.score 0 T u 0) X.law X.law ∧
          ∃ U : S → ℝ, Integrable U X.law ∧ (∫ ω, U ω ∂X.law) ≤ C * Z ∧
            ∀ᵐ ω ∂X.law, 0 ≤ U ω ∧ (∃ x p, Split X u d T x p ω) ∧
              ∀ x p, Split X u d T x p ω → p ≤ X.score d T u 0 ω ∧
                Z / 2 * (|(x:ℝ) - ν * T| / W) ≤ U ω + X.score 0 d u x ω - d * X.speed u

/-- E:power-extension and Step 3 of L:power-join-deficit, at every site x at once. The score
of the first piece is compared with the mean at duration T by adding fresh clocks of duration
ηT. It is stated on the model space, where fresh clocks can be added. -/
def UniformExtension : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η θ : ℝ, 0 < η → η ≤ 1 → 0 < θ → ∃ D : ℝ, 1 ≤ D ∧
      ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ (X : Diagram Film) (a : ℝ), X.N = frames → X.B = flags → Margin X b a →
          ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ Usable X h a (momentOrder H) →
            ∀ u ν : ℝ, Relevant h X.speed a u T 1 →
              (∀ w, X.speed u + ν * (w - u) ≤ X.speed w) →
              let Z := fun t => heightScale h X.speed a u t 1
              let W := widthScale h X.speed a u T 1
              ∃ V : Film → ℝ, Integrable V X.law ∧
                (∫ f, V f ∂X.law) ≤ D * (base H)⁻¹ ^ 4 * Z T ∧
                ∀ᵐ f ∂X.law, 0 ≤ V f ∧ ∀ x : ℤ,
                  X.score 0 (T - η * T) u x f + η * T * X.speed u ≤
                    X.mean T u + C * Z (η * T) +
                      θ * Z T * (1 + |(x:ℝ) - ν * T| / W) + V f

/-- L:power-join-deficit, E:power-join-deficit. -/
def UniformJoinDeficit : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
        ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ Usable X h a (momentOrder H) → ∀ u : ℝ, |u| < a →
            2 * deficit X T u ≤ deficit X ((2 - η) * T) u + heightScale h X.speed a u T 1 / 20

/-- The iterated bound D(T) ≤ S_T/10 in the proof of P:power-chord. -/
def UniformBias : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let h := powers H K ζ
        K ∈ Usable X h a (momentOrder H) → ∀ u : ℝ, |u| < a →
          deficit X T u ≤ heightScale h X.speed a u T 1 / 10

end TetrominoDeposition.Mix
