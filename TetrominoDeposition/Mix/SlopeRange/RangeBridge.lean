/-
Proof module bridge: `UniformSpatialSlopeOne` implies `UniformRange`.
-/
module

public import TetrominoDeposition.Mix.SpatialSlopeOneTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open TetrominoDeposition TetrominoDeposition.Mix TetrominoDeposition.Ages
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix

universe u

lemma exists_pulled_test {i : ℤ} {r₁ r₂ : ℝ} {A₁ A₂ B : Graphical.Time} (hr : r₁ = r₂) (hA : A₁ = A₂)
    (F : Set (closeSites i r₁ → Graphical.Time → ℕ × ℝ)) (hF : MeasurableSet F) :
    ∃ G : Set (closeSites i r₂ → Graphical.Time → ℕ × ℝ), MeasurableSet G ∧
      ∀ {Ω : Type u} (N : Ω → Graphical.Counts) (W : Ω → Noise) (ω : Ω),
        boxInput N W (closeSites i r₂) A₂ B ω ∈ G ↔
          boxInput N W (closeSites i r₁) A₁ B ω ∈ F := by
  subst r₂
  subst A₂
  exact ⟨F, hF, fun _ _ _ => Iff.rfl⟩

/-- `UniformSpatialSlopeOne` contains `UniformRange`: take `m = n`, `x = n` so tolerance is `1*n +
n = 2*n` and `R_sp e = 2^e * (2n) = R (e + 1)`. -/
theorem uniformRange_of_slopeOne (hS : UniformSpatialSlopeOne.{u}) :
    UniformRange.{u} := by
  obtain ⟨p, hp, hS⟩ := hS
  intro om hom hom1
  obtain ⟨C, c, hC, hc, hS⟩ := hS om hom hom1
  refine ⟨C, c, hC, hc, ?_⟩
  intro α hα t i n hn R
  have hRad : ∀ e : ℕ, (2 : ℝ) ^ e * ((n : ℝ) + (n : ℝ)) = ((R (e + 1) : Graphical.Time) : ℝ) := by
    intro e
    change (2 : ℝ) ^ e * ((n : ℝ) + (n : ℝ)) = (((2 : Graphical.Time) ^ (e + 1) * n : Graphical.Time) : ℝ)
    push_cast
    rw [pow_succ]
    ring
  have hAeq : ∀ e : ℕ, (t - Real.toNNReal ((2 : ℝ) ^ e * ((n : ℝ) + (n : ℝ)))) = t - R (e + 1) := by
    intro e
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hRad e
  obtain ⟨Fsp, hFmeas, hFsp⟩ := hS α hα t i n hn (n : ℝ) n.cast_nonneg
  have hex : ∀ e : ℕ, ∃ G : Set (closeSites i ((R (e + 1) : Graphical.Time) : ℝ) → Graphical.Time → ℕ × ℝ),
      MeasurableSet G ∧
        ∀ {Ω' : Type u} (N' : Ω' → Graphical.Counts) (W' : Ω' → Noise) (ω : Ω'),
          boxInput N' W' (closeSites i ((R (e + 1) : Graphical.Time) : ℝ)) (t - R (e + 1)) t ω ∈ G ↔
            boxInput N' W' (closeSites i ((2 : ℝ) ^ e * ((n : ℝ) + (n : ℝ))))
              (t - Real.toNNReal ((2 : ℝ) ^ e * ((n : ℝ) + (n : ℝ)))) t ω ∈ Fsp e :=
    fun e => exists_pulled_test (hRad e) (hAeq e) (Fsp e) (hFmeas e)
  choose G hGmeas hGeq using hex
  let Fm : (e : ℕ) → Set (closeSites i ((R e : Graphical.Time) : ℝ) → Graphical.Time → ℕ × ℝ) :=
    fun e => Nat.rec (motive := fun m =>
      Set (closeSites i ((R m : Graphical.Time) : ℝ) → Graphical.Time → ℕ × ℝ))
      (∅ : Set (closeSites i ((R 0 : Graphical.Time) : ℝ) → Graphical.Time → ℕ × ℝ))
      (fun k _ => G k) e
  refine ⟨Fm, ?_, ?_⟩
  · intro e
    cases e with
    | zero => exact MeasurableSet.empty
    | succ k => exact hGmeas k
  · intro S _ X hXα
    have hsp := hFsp S X hXα
    dsimp only at hsp ⊢
    constructor
    · filter_upwards [hsp.1] with ω hω
      intro ⟨j, hj, hdiff⟩
      have hbad : ∃ j : ℤ, |j - i| ≤ n ∧
          (1 : ℝ) * (n : ℝ) + (n : ℝ) < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω| := by
        refine ⟨j, hj, ?_⟩
        linarith
      obtain ⟨e, he⟩ := hω hbad
      refine ⟨e + 1, ?_⟩
      exact (hGeq e (eClocks X) (sNoise X) ω).mpr he
    · intro e
      cases e with
      | zero =>
          change X.law.real (∅ : Set S) ≤ _
          rw [measureReal_empty]
          exact le_of_lt (by positivity)
      | succ k =>
          have hset : {ω : S | boxInput (eClocks X) (sNoise X)
              (closeSites i ((R (k + 1) : Graphical.Time) : ℝ)) (t - R (k + 1)) t ω ∈ G k} =
              {ω : S | boxInput (eClocks X) (sNoise X)
                (closeSites i ((2 : ℝ) ^ k * ((n : ℝ) + (n : ℝ))))
                (t - Real.toNNReal ((2 : ℝ) ^ k * ((n : ℝ) + (n : ℝ)))) t ω ∈ Fsp k} := by
            ext ω
            exact hGeq k (eClocks X) (sNoise X) ω
          calc X.law.real _ = X.law.real _ := congrArg (fun E => X.law.real E) hset
            _ ≤ C * Real.exp (-(c * (1 : ℝ) ^ p *
                ((2 : ℝ) ^ k * ((n : ℝ) + (n : ℝ))) ^ (1 - om))) := hsp.2 k
            _ = C * Real.exp (-(c * ((R (k + 1) : Graphical.Time) : ℝ) ^ (1 - om))) := by
                rw [Real.one_rpow, mul_one, hRad k]

end TetrominoDeposition.Mix
