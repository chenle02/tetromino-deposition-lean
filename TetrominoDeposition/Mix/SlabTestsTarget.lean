/-
Le Chen. Statement only: the local tests that give the good slab and the
old continuation of unit B1. Book, Chapter 19, L:mix-a19 ("Lists", "A mesh for the whole
region", "Finding the slab and paying for the tests"), with L:mix-a17.
-/
module

public import TetrominoDeposition.Mix.SlabStepTarget
public import TetrominoDeposition.Mix.FailedTestsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- The top of the slab i of length l below r₀. The slab i is [slabTop (i+1), slabTop i]. -/
def slabTop (r₀ l : Time) (i : ℕ) : Time := r₀ - i * l

/-- R₀ of the book for N slabs of length l. -/
def slabReach (h : ℝ) (N : ℕ) (l : Time) : ℝ := 2*h + 5 + N * l

/-- The extra test G fails in the slab i at the centre x₀. It reads the sites within B l of x₀
during the slab. -/
def slabFails {S : Type*} [MeasurableSpace S] (X : Diagram S) (r₀ l : Time) (B : ℝ)
    (G : ℕ → (x₀ : ℤ) → Set (closeSites x₀ (B * l) → Time → ℕ × ℝ)) (i : ℕ) (x₀ : ℤ) : Set S :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) (slabTop r₀ l (i+1))
    (slabTop r₀ l i) ω ∈ G i x₀}

/-- What the tests give at the site k below the cut r: one of the N slabs, with a centre within
100 R₀ of k, is good on the old clocks, carries the old continuation and passes the extra test.
The numbers are those of L:mix-a19: slack h, time rate 100, loss 300 h on the way to k, δ = b/10^5
and κ = b l / (10^5 (g+500)). -/
def SlabFound {S : Type*} [MeasurableSpace S] (X : Diagram S) (r : Time) (h b W B : ℝ) (l : Time)
    (N : ℕ) (G : ℕ → (x₀ : ℤ) → Set (closeSites x₀ (B * l) → Time → ℕ × ℝ)) (k : ℤ) (ω : S) :
    Prop :=
  let r₀ : Time := r - h.toNNReal
  let g : ℝ := X.speed 0
  ∃ i < N, ∃ x₀ : ℤ, |(x₀:ℝ) - k| ≤ 100 * slabReach h N l ∧
    GoodSlab X.d (eClocks X ω) (sNoise X ω) (slabTop r₀ l (i+1)) (slabTop r₀ l i) x₀
      (slabReach h N l) W h 100 g (b * l / (10^5 * (g + 500))) ∧
    OldPath X.d (eClocks X ω) (sNoise X ω) (slabTop r₀ l (i+1)) (slabTop r₀ l i) r₀ r x₀ k g
      (300 * h) (b * l / 10^5) ∧
    ω ∉ slabFails X r₀ l B G i x₀

/-- **The tests for the slab.** The gain b may be as small as h^(-γ), where γ is at most an
absolute number. For h^P slabs, P large, there is a family of local tests in the form of
`FailedTests`: at the radius 2^L at most K (2^L)^n tests, none below ρ h, each failing with
probability at most K exp(-c₀ 2^(L(1-om))) at every fixed site. On one full event, at every site
k where no test fails, a good slab is found. The extra test G is arbitrary. It is meant for the
exclusions after the replacement (unit A6), and at a fixed slab and centre it fails with
probability at most A exp(-a √h). All constants come before the fraction. -/
def UniformSlabTests.{v} : Prop :=
  ∃ γ₀ w₀ : ℝ, 0 < γ₀ ∧ 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ om : ℝ, 0 < om → om < 1 → ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      ∀ B A a : ℝ, 1 ≤ B → 0 ≤ A → 0 < a →
        ∃ (ρ K c₀ H : ℝ) (n : ℕ), 0 < ρ ∧ 0 ≤ K ∧ 0 < c₀ ∧ 1 ≤ H ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (h b W : ℝ) (l r : Time),
            H ≤ h → h ^ (-γ) ≤ b → b ≤ 1 → 10^10 * h ≤ b * l → b * l ≤ 2 * 10^10 * h →
            0 ≤ W → W + 1 ≤ w₀ * b * h →
            let N : ℕ := ⌈h ^ P⌉₊
            slabReach h N l < r →
            ∀ G : ℕ → (x₀ : ℤ) → Set (closeSites x₀ (B * l) → Time → ℕ × ℝ),
              (∀ i x₀, MeasurableSet (G i x₀)) →
              (∀ i < N, ∀ x₀, X.law.real (slabFails X (r - h.toNNReal) l B G i x₀) ≤
                A * Real.exp (-a * √h)) →
              ∃ (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time)
                (F : (L : ℕ) → ι → (i : ℤ) →
                  Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)),
                (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L ∧ v j ≤ r) ∧
                (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) ∧
                (∀ L j i, MeasurableSet (F L j i)) ∧
                (∀ L, ∀ j ∈ I L, ∀ i, X.law.real (boxFails X (2 ^ L) (r - v j) (F L j) i) ≤
                  K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) ∧
                ∀ᵐ ω ∂X.law, ∀ k : ℤ,
                  (∀ L, ∀ j ∈ I L, ω ∉ boxFails X (2 ^ L) (r - v j) (F L j) (k + x j)) →
                    SlabFound X r h b W B l N G k ω

end TetrominoDeposition.Mix
