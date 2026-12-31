/- Le Chen. T:width-limit. One observation in mean square. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Moving

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

private lemma power_mono {s t : Time} (hs : s ≤ t) (q : ℕ) :
    Transfer.momentBound s q ≤ Transfer.momentBound t q := by
  unfold Transfer.momentBound
  gcongr

private lemma fourth (x y : ℝ) : ((x-y)^2)^2 ≤ 8*(x^4+y^4) := by
  have h : (x + -y)^4 ≤ 2^(4-1:ℕ) * (x^4+(-y)^4) := Even.add_pow_le (by decide)
  rw [← pow_mul, sub_eq_add_neg]
  norm_num [show (-y)^4 = y^4 by ring] at h ⊢
  exact h

private lemma vanish {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ}
    (hx : ∀ i, MemLp (X i) 2 P) (hy : MemLp Y 2 P)
    (h4 : ∀ i, Integrable (fun ω => X i ω ^ 4) P ∧ (∫ ω, X i ω ^ 4 ∂P) ≤ C)
    (hy4 : Integrable (fun ω => Y ω ^ 4) P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, X i ω = Y ω) :
    Tendsto (fun i => mse P (fun ω => X i ω - Y ω) 0) atTop (𝓝 0) := by
  let F := fun i ω => (X i ω - Y ω)^2
  have hf (i : ℕ) : Integrable (F i) P := ((hx i).sub hy).integrable_sq
  have h2 (i : ℕ) : Integrable (fun ω => F i ω ^ 2) P ∧
      (∫ ω, F i ω ^ 2 ∂P) ≤ 8*(C + ∫ ω, Y ω ^ 4 ∂P) := by
    have hu : Integrable (fun ω => 8 * (X i ω ^ 4 + Y ω ^ 4)) P := ((h4 i).1.add hy4).const_mul (8 : ℝ)
    have hf2 : Integrable (fun ω => F i ω ^ 2) P := by
      refine hu.mono' ((hf i).aestronglyMeasurable.pow 2) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact fourth _ _
    refine ⟨hf2, (integral_mono hf2 hu fun ω => fourth _ _).trans ?_⟩
    rw [integral_const_mul, integral_add (h4 i).1 hy4]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (h4 i).2 _) (by norm_num)
  have eq : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, F i ω = (0 : ℝ) := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with i hi
    simp [F,hi]
  simpa only [F,mse,sub_zero,integral_zero] using
    (Transfer.integral_limit hf (integrable_const 0) h2 (integrable_const _) eq)

lemma observe (h : Inputs μ P N B) {L : ℕ → ℕ} [∀ i, NeZero (L i)]
    (hL : Tendsto L atTop atTop) (ha : ∀ i, Admissible (L i) μ)
    {s : ℕ → Time} {t : Time} (hs : Tendsto s atTop (𝓝 t)) (q : ℕ) (x : ℤ) :
    Tendsto (fun i => mse P (fun ω =>
      board (L i) (N ω) (B ω) (s i) (x : ZMod (L i)) ^ q - site q t x (N ω) (B ω)) 0)
      atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := hs.bddAbove_range
  refine vanish (C := Transfer.momentBound T (q*4))
    (X := fun i ω => board (L i) (N ω) (B ω) (s i) x ^ q)
    (fun i => column_mem h (ha i) (s i) q x) (site_mem h t x q) ?_ ?_
    (moving h hL hs q x)
  · intro i
    obtain ⟨hi,hb⟩ := column_power h (ha i) (s i) x (q*4)
    simpa only [pow_mul] using And.intro hi (hb.trans (power_mono (hT (mem_range_self i)) _))
  · simpa only [site,pow_mul] using site_integrable h t x (q*4)

end TetrominoDeposition.FiniteRing.Limit
