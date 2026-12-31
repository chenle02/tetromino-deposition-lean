/-
Le Chen. The oscillation and the anchored mixed moment with the constants of the inputs.
T:mix-order, Book, Chapter 19, L:mix-maxima. BlockWaves, MixedAnchor and RoundError with
their constants written out.
-/
module

public import TetrominoDeposition.Gaussian.CommonEnergy
public import TetrominoDeposition.Gaussian.BlockWaves
public import TetrominoDeposition.Gaussian.MixedAnchor
public import TetrominoDeposition.Gaussian.RoundError
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} {c C δ K : ℝ}

lemma ProfileBounds.wave (h : ProfileBounds μ c C) : WaveBound μ C := by
  intro l hl x
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  obtain ⟨hi, he⟩ := (h.2.2.2 l hl).2 x
  have eq : Real.sqrt l ^ 4 = (l:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hl'.le]
  simp only [Gaussian.wave, div_pow, eq]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  exact (div_le_iff₀ (sq_pos_of_pos hl')).mpr he

lemma MixedBound.anchor (h : MixedBound μ δ K)
    (hp : ∀ j : ℤ, μ.map (fun (X : Profile ℝ) i => X (j+i) - X j) = μ)
    {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hln : l ≤ n) {x : ℤ} (hx : 0 ≤ x) (hxn : x ≤ n)
    (I : Finset ℤ) (hI : I.Nonempty) (hs : I ⊆ Finset.Icc (-4*(n:ℤ)) 0) :
    AnchorBound μ n l x I hI (K * ((5*(n:ℝ)) ^ (1-δ) / n)) := by
  intro f c
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨g, hg⟩ := anchor_offer hI x (Real.sqrt_pos.mpr hnp) f c
  let J := insert (0:ℤ) (I.image fun i => i-x)
  have hJ : J.Nonempty := Finset.insert_nonempty _ _
  have hsub : J ⊆ Finset.Icc (-((5*n:ℕ):ℤ)) 0 := by
    intro i hi
    rw [Finset.mem_Icc]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have := Finset.mem_Icc.mp (hs hj)
    omega
  obtain ⟨hi, he⟩ := h (5*n) l hl (by omega) J hJ hsub g
  let T := fun (X : Profile ℝ) (i : ℤ) => X (x+i) - X x
  have ht : HasLaw T μ μ :=
    ⟨(Measurable.of_eval fun i => (measurable_pi_apply (x+i)).sub
      (measurable_pi_apply x)).aemeasurable, hp x⟩
  let W := fun X : Profile ℝ => X l * offered J hJ g X
  have eq : (fun X => jumpAt n l x X * anchored n x I hI f c X) =
      fun X => W (T X) / n := by
    funext X
    have e : offered J hJ g (T X) / Real.sqrt n = anchored n x I hI f c X := hg X
    rw [← e, jumpAt, div_mul_div_comm, ← sq, Real.sq_sqrt hnp.le]
  dsimp only
  rw [eq]
  refine ⟨(ht.integrable_comp hi).div_const _, ?_⟩
  have ei : (∫ X, W (T X) ∂μ) = ∫ X, W X ∂μ := ht.integral_comp hi.aestronglyMeasurable
  rw [integral_div, ei, abs_div, abs_of_pos hnp, ← mul_div_assoc]
  push_cast at he
  exact div_le_div_of_nonneg_right he hnp.le

lemma ProfileBounds.round [IsProbabilityMeasure μ] (h : ProfileBounds μ c C) (hC : 0 < C)
    {n d : ℕ} {τ : ℝ} {I : Finset ℤ} (hd : 1 ≤ d) (hdn : d ≤ n) (hi : I ⊆ radius n)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : Real.sqrt d ≤ Real.sqrt n * τ^3)
    (hI : I.Nonempty) (f : ℤ → ℝ) :
    |(∫ X, offered I hI f X ∂μ) -
      (∫ X, offered (I.image (gridRound d)) (hI.image _) (gridOffer I d f) X ∂μ)| ≤
      (1+4*C) * (Real.sqrt n * τ) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hd.trans hdn))
  refine MeanBudget.compare (round_budget (oscillation d) (mul_pos hs ht)
    (by decide : 4 ≠ 0) ?_ (fun j _ => (h.2.2.2 d hd).2 j)
    (profile_round_scale hd hdn hi hC.le ht ht1 hr) ?_)
    (offered_integrable hI f fun i => (h.2.1 i).1)
    (offered_integrable (hI.image _) _ fun i => (h.2.1 i).1)
  · intro j _ X
    exact (abs_nonneg _).trans (Finset.le_sup' (fun k => |X (j+k) - X j|)
      (show (0:ℤ) ∈ radius d from Finset.mem_Icc.mpr (by omega)))
  intro X
  obtain ⟨i, hj, he⟩ := grid_error d hI f X
  refine ⟨_, Finset.mem_image_of_mem (gridRound d) hj, he.trans ?_⟩
  obtain ⟨h₁, h₂⟩ := gridRound_bounds hd i
  have hmem : i - gridRound d i ∈ radius d := Finset.mem_Icc.mpr (by omega)
  have hh : |X (gridRound d i + (i - gridRound d i)) - X (gridRound d i)| ≤
      oscillation d (gridRound d i) X :=
    Finset.le_sup' (fun k => |X (gridRound d i+k) - X (gridRound d i)|) hmem
  rwa [add_sub_cancel] at hh

end TetrominoDeposition.Gaussian
