/-
Le Chen. Compare the original offers with those on the block grid. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkBounds
public import TetrominoDeposition.Gaussian.GridOffers
public import TetrominoDeposition.Gaussian.RoundScale
public import TetrominoDeposition.Gaussian.RoundBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ≥0}
  {I : Finset ℤ} {n d p : ℕ} {τ : ℝ}

lemma profile_round_error (hp : ProfileInput μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} {τ : ℝ} {I : Finset ℤ},
      1 ≤ d → d ≤ n → I ⊆ radius n → 0 < τ → τ ≤ 1 →
      Real.sqrt d ≤ Real.sqrt n * τ^3 → ∀ (hI : I.Nonempty) (f : ℤ → ℝ),
        |(∫ X, offered I hI f X ∂μ) -
          (∫ X, offered (I.image (gridRound d)) (hI.image _) (gridOffer I d f) X ∂μ)| ≤
          C * (Real.sqrt n * τ) := by
  obtain ⟨_,C,_,hc,h⟩ := hp.2.2.2
  refine ⟨1+4*C,by positivity,?_⟩
  intro n d τ I hd hdn hi ht ht1 hr hI f
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hd.trans hdn))
  refine MeanBudget.compare (round_budget (oscillation d) (mul_pos hs ht)
    (by decide : 4 ≠ 0) ?_ (fun j _ => (h d hd).2 j)
    (profile_round_scale hd hdn hi hc.le ht ht1 hr) ?_)
    (offered_integrable hI f fun i => (hp.2.1 i).1)
    (offered_integrable (hI.image _) _ fun i => (hp.2.1 i).1)
  · intro j _ X
    exact (abs_nonneg _).trans (Finset.le_sup' (fun k => |X (j+k) - X j|)
      (show (0:ℤ) ∈ radius d from Finset.mem_Icc.mpr (by omega)))
  intro X
  obtain ⟨i,hj,he⟩ := grid_error d hI f X
  refine ⟨_,Finset.mem_image_of_mem (gridRound d) hj,he.trans ?_⟩
  obtain ⟨h₁,h₂⟩ := gridRound_bounds hd i
  have hmem : i - gridRound d i ∈ radius d := Finset.mem_Icc.mpr (by omega)
  have hh : |X (gridRound d i + (i - gridRound d i)) - X (gridRound d i)| ≤
      oscillation d (gridRound d i) X :=
    Finset.le_sup' (fun k => |X (gridRound d i+k) - X (gridRound d i)|) hmem
  rwa [add_sub_cancel] at hh

lemma walk_round_error (hw : Walk ν D) (hd : 1 ≤ d) (hdn : d ≤ n) (hi : I ⊆ radius n)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : Real.sqrt d ≤ Real.sqrt n * τ^3)
    (hp : p ≠ 0) (hm : (n:ℝ)*τ^p ≤ 1) (hI : I.Nonempty) (f : ℤ → ℝ) :
    |(∫ X, offered I hI f X ∂ν) -
      (∫ X, offered (I.image (gridRound d)) (hI.image _) (gridOffer I d f) X ∂ν)| ≤
      (1+3*(∫ z : ℝ, |z|^p ∂gaussianReal 0 D)) * (Real.sqrt n * τ) := by
  have hc : 0 ≤ ∫ z : ℝ, |z|^p ∂gaussianReal 0 D :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hd.trans hdn))
  refine MeanBudget.compare (round_budget (fun i (X : Profile ℝ) => |X i - X (gridRound d i)|)
    (mul_pos hs ht) hp (fun _ _ _ => abs_nonneg _) (fun i _ =>
      walk_segment_moment hw (gridRound_bounds hd i).1 (gridRound_bounds hd i).2.le p)
    (walk_round_scale (hd.trans hdn) hi hc ht ht1 hr hm) (grid_error d hI f))
    (offered_integrable hI f fun i => (walk_mean hw i).1)
    (offered_integrable (hI.image _) _ fun i => (walk_mean hw i).1)

end TetrominoDeposition.Gaussian
