/-
Le Chen. Numerical choices for the gain with endpoint prices. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

/-- E:rc-balance and the constants for L:rc-gain. H and D are arbitrary
lower cutoffs on h and L/W. U covers both return constants at fixed
success probability. Choose d before L. The probability floor p is
uniform in L and in every match T. J counts whole level steps from
−δmB(h) up to −δmB(h)/2. The CDF comparison is separate. -/
def Balance : Prop :=
  ∀ (B : ℝ → ℝ) (t₀ a b R : ℝ), Box.firstRatios B t₀ a R →
    a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
    ∀ H D δ M K₀ C U K : ℝ, 0 < δ → 0 ≤ M → 0 ≤ K₀ → 0 < C → 0 < U → 1 ≤ K →
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (L₀ : ℕ) (p : ℝ), 6 ≤ L₀ ∧ 0 < p ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L : ℝ) →
          let A := Real.sqrt (L : ℝ)
          let h := T / d
          let w := B h
          let ρ := A / w
          let m := ⌈ρ ^ (3/2 : ℝ)⌉₊
          let r := (m : ℝ) * h
          let J := ⌊δ * m * w / (2 * ((2*K+1) * A))⌋₊
          B T = A ∧ t₀ ≤ h ∧ H ≤ h ∧ 0 < w ∧ D * w^2 ≤ L ∧
          1 ≤ ρ ∧ (d : ℝ)^a / R ≤ ρ ∧ ρ ≤ R * (d : ℝ)^b ∧
          1 ≤ m ∧ m ≤ d ∧ h ≤ r ∧ r ≤ T ∧
          (L : ℝ) / w^2 = ρ^2 ∧ Real.sqrt ρ ≤ m * w / A ∧
          Real.sqrt ρ / 2 ≤ (L : ℝ) / (m * w^2) ∧
          w^2 ≤ ((L / 16 : ℕ) : ℝ) ∧
          4*(K*A) + 4*(K₀*m*w) + M*m*w ≤ (L : ℝ) / (12*w) ∧
          B r / (m*w) ≤ R * (m : ℝ)^(b-1) ∧
          (B r)^2 / L ≤ R^2 * (m : ℝ)^(2*b) / ρ^2 ∧
          U * (B r)^2 ≤ ((L / 16 : ℕ) : ℝ) ∧ U * B r < δ*m*w/2 ∧
          δ / (4*(2*K+1)) * Real.sqrt ρ ≤ J ∧
          (J : ℝ) * ((2*K+1)*A) ≤ δ*m*w/2 ∧
          (3/4 : ℝ)^J * (Real.log 2 + C*m*ρ^2) < Real.log 4 ∧
          p ≤ Real.exp (-(C*m*ρ^2))

end TetrominoDeposition.Ring
