/-
Le Chen. Transfer of bounded local tests in physical units. Book, Chapter 15 (E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsAverage
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace StationaryMoments

variable {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω)
  {ν : Measure (Profile ℝ)}

/-- Unscaled increment on the physical clock of the diagram. -/
def inc (i j : ℤ) (t : Time) (ω : Ω) :=
  scoreFromZero X.N (marks ∘ X.B) .output 0 i t ω -
    scoreFromZero X.N (marks ∘ X.B) .output 0 j t ω

lemma large_age (s : ℝ) : ∀ᶠ t in atTop, s ≤ (X.physical t : ℝ) := by
  filter_upwards [eventually_ge_atTop (s * (X.α : ℝ)), eventually_ge_atTop 0] with t ht ht'
  rw [Ages.Diagram.physical, Real.coe_toNNReal _ (div_nonneg ht' X.pos.le)]
  exact (le_div_iff₀ X.pos).mpr ht

lemma unscale (t : ℝ) (i j : ℤ) (ω : Ω) :
    let Y := Ages.repin (fun k => X.score 0 t 0 k ω)
    Y i / X.d - Y j / X.d = inc X i j (X.physical t) ω := by
  have h : X.slab 0 t = initialWindow (X.physical t) := by
    simp [Ages.Diagram.slab, moveWindow, initialWindow, Ages.Diagram.physical]
  dsimp only [Ages.repin, Ages.Diagram.score, inc, scoreFromZero, Function.comp_apply]
  rw [h, zero_div, ← sub_div, div_eq_iff X.d_pos.ne']
  ring

variable {X} {g : ℝ → ℝ} {c M : ℝ}

/-- A bounded continuous test of any two sites passes through the time averages.
It only needs an estimate for sufficiently late ages. -/
lemma test_le (hl : X.FlatLimit ν) (i j : ℤ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ M)
    (hle : ∀ᶠ t in atTop, (∫ ω, g (inc X i j (X.physical t) ω) ∂X.law) ≤ c) :
    (∫ Y, g (Y i - Y j) ∂physicalLaw X ν) ≤ c := by
  let F := fun Y : Profile ℝ => g (Y i / X.d - Y j / X.d)
  have hf : Continuous F := hg.comp (((continuous_apply i).div_const _).sub
    ((continuous_apply j).div_const _))
  have he : (∫ Y, g (Y i - Y j) ∂physicalLaw X ν) = ∫ Y, F Y ∂ν := by
    unfold physicalLaw
    exact integral_map (Measurable.of_eval fun k =>
      (measurable_pi_apply k).div_const X.d).aemeasurable
      (hg.measurable.comp ((measurable_pi_apply i).sub
        (measurable_pi_apply j))).aestronglyMeasurable
  rw [he]
  obtain ⟨T, ht, hT, h⟩ := hl.2.2
  have hj : ∃ J : Finset ℤ, ∀ P Q : Profile ℝ, EqOn P Q (J : Set ℤ) → F P = F Q := by
    refine ⟨{i,j}, fun P Q hPQ => ?_⟩
    unfold F
    rw [hPQ (show i ∈ (({i,j} : Finset ℤ) : Set ℤ) by simp),
      hPQ (show j ∈ (({i,j} : Finset ℤ) : Set ℤ) by simp)]
  obtain ⟨hi, hlim⟩ := h F hf (show ∃ B : ℝ, ∀ Y, |F Y| ≤ B from ⟨M, fun _ => hb _⟩) hj
  refine average_le ht hT hi hlim (M := M) ?_ ?_
  · intro t
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := X.law) (f := fun ω => F (Ages.repin (fun k => X.score 0 t 0 k ω)))
      (C := M) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  · filter_upwards [hle] with t ht'
    simpa only [F, unscale] using ht'

lemma test_ge (hl : X.FlatLimit ν) (i j : ℤ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ M)
    (hge : ∀ᶠ t in atTop, c ≤ (∫ ω, g (inc X i j (X.physical t) ω) ∂X.law)) :
    c ≤ (∫ Y, g (Y i - Y j) ∂physicalLaw X ν) := by
  have h := test_le (g := fun x => -g x) (c := -c) (M := M) hl i j hg.neg
    (fun x => by simpa using hb x) (by simpa only [integral_neg, neg_le_neg_iff] using hge)
  simpa only [integral_neg, neg_le_neg_iff] using h

end StationaryMoments

end TetrominoDeposition.Cell
