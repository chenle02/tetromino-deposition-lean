/-
Le Chen. The stationary profile as the input of the Gaussian comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.ProfileInputTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical Cell Endgame

universe u

/-- The fourth moment in the form of `ProfileInput`. -/
lemma fourth_oscillation {σ : Law} (h : Oscillation σ) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, Integrable (fun X => oscillation n j X ^ 4) σ ∧
      (∫ X, oscillation n j X ^ 4 ∂σ) ≤ C * (n:ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := h 4 (by norm_num)
  refine ⟨C, hC, fun n hn j => ?_⟩
  have e : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) x
  have hs : Real.sqrt n ^ (4 : ℝ) = (n : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  obtain ⟨-, hi, hb⟩ := h n hn j
  simp only [e, hs] at hi hb
  exact ⟨hi, hb⟩

theorem profileSupply : ProfileSupply.{u} := by
  obtain ⟨hflat, hlaw, hwalk⟩ := spatialOscillation.{u}
  refine ⟨fun α v₀ σ hσ => ?_, fun α hα q hq => ?_, fun D ν _ hν q hq => ?_⟩
  · obtain ⟨hp, h0, hshift, hmean, ⟨c, _, hc, -, hrough⟩, ⟨K, hK⟩, -⟩ := hσ
    haveI := hp
    have ho : Oscillation σ := hlaw K σ hK
    obtain ⟨C, hC, h4⟩ := fourth_oscillation ho
    have hmap : ∀ j : ℤ, σ.map (fun (X : Profile ℝ) i => X (j+i) - X j) = σ := fun j => by
      have e : (fun (X : Profile ℝ) i => X (j+i) - X j) =
          fun X => Ages.repin (Graphical.shift j X) := by
        funext X i
        simp [Ages.repin, Graphical.shift, add_comm]
      rw [e]
      exact (hshift j).map_eq
    exact ⟨⟨h0, hmean, hmap, c, C, hc, hC,
      fun n hn => ⟨(hrough n hn).2.1, h4 n hn⟩⟩, ho⟩
  · obtain ⟨K, hK⟩ := hα
    obtain ⟨C, hC, h⟩ := hflat K q hq
    exact ⟨C, hC, fun Ω _ P _ N M hM t ht n hn y => h Ω P _ (hK Ω P N M hM t ht) n hn y⟩
  · obtain ⟨C, hC, h⟩ := hwalk D 1 le_rfl
    exact (h ν hν).2 q hq

end TetrominoDeposition.Gaussian
