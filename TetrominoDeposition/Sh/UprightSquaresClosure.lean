/-
Le Chen. T:sh-order, I16b proved: adjacent squares of the stationary profile of the bar.
Book, Chapter 20. The bar's copy of `AnchorSquaresClosure`.
-/
module

public import TetrominoDeposition.Sh.UprightSquaresTarget
public import TetrominoDeposition.Sh.UprightAges.Block

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh

open Graphical Endgame Upright.Age Cell.SquareBlocksProof
open Adjacent (indep_pull)

universe u

/-- The blocks of one law, from the scale, the two tails in slab form and the gradient bound. -/
theorem Upright.Age.blocks {g b F : ℝ → ℝ} {σ : Gaussian.Law} {v C c t₀ : ℝ}
    (hσ : UprightProfile.{u} σ) (hI : Cell.PhysicalScaleProps g b)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t)
    (hF : Moments.{u} F) (hP : Roughness σ F) (hC : 0 < C) (hc : 0 < c)
    (hT : ∀ s₀ : ℝ, t₀ ≤ s₀ → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → SlabTails (3/4) v b C c s₀ P N)
    (hG : GradientBound.{u} σ b C t₀) : Cell.SquareBlocks.{u} σ := by
  intro K
  have _ := hσ.1.1
  obtain ⟨D, m₀, hD, hm₀, one⟩ := confined_block hI hg hF hC hc hT t₀ K
  let E := C ^ ((2 : ℝ) / 7) * (256 * max (F (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1)
  have hE : 0 < E := by
    have : 0 < max (F (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1 := one_pos.trans_le (le_max_right _ _)
    positivity
  refine ⟨2 * (E + D), m₀, by positivity, hm₀, fun m hm l hl hlm x => ?_⟩
  obtain ⟨S, r, hS, hS0, hw, hr, one⟩ := one m hm l hl hlm
  obtain ⟨Ω, _, P, _, N, -, hN, -⟩ := Cell.bits_exist.{u} 1
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have pB := hI.1 S S0
  have snd : HasLaw Prod.snd P (σ.prod P) := measurePreserving_snd.hasLaw
  let y (j : ℕ) : ℤ := x + (j : ℤ) * l
  let Y₀ (j : ℕ) := boxBlock N r S l (y j)
  have h1 (j : ℕ) := one Ω P N hN (y j)
  refine ⟨Profile ℝ × Ω, inferInstance, σ.prod P, inferInstance, evolved N S l x,
    fun j z => Y₀ j z.2, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
  · have law := hσ.1.2.2.2.2.2 Ω P N hN S
    have m : Measurable (fun (X : Profile ℝ) (j : ℕ) => Gaussian.increment l x j X) := by
      unfold Gaussian.increment; fun_prop
    exact HasLaw.comp ⟨m.aemeasurable, rfl⟩ law
  · exact (h1 j).1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  · obtain ⟨-, h2, h3, -, -⟩ := h1 j
    obtain ⟨d1, d2⟩ := block_squares hP hF hσ hC hG hN
      (t := (S : Time)) (by exact_mod_cast hS) hS0 pB hl x j
    have d3 := d2.trans (mul_le_mul_of_nonneg_left (width_power (hm₀.trans hm) pB hw) hE.le)
    have e1 : MemLp (fun z : Profile ℝ × Ω =>
        flatBlock N S l (y j) z.2 ^ 2 - Y₀ j z.2 ^ 2) 2 (σ.prod P) :=
      h2.comp_measurePreserving measurePreserving_snd
    have e2 := (snd.integral_comp h2.integrable_sq.aestronglyMeasurable).trans_le h3
    obtain ⟨a1, a2⟩ := second_add d1 e1 d3 e2
    have e (z : Profile ℝ × Ω) : evolved N S l x j z ^ 2 - flatBlock N S l (y j) z.2 ^ 2 +
        (flatBlock N S l (y j) z.2 ^ 2 - Y₀ j z.2 ^ 2) = evolved N S l x j z ^ 2 - Y₀ j z.2 ^ 2 :=
      sub_add_sub_cancel _ _ _
    simp only [y] at e
    simp only [y, e] at a1 a2
    exact ⟨a1, a2.trans_eq (by ring)⟩
  · obtain ⟨-, -, -, h4, h5⟩ := h1 j
    exact ⟨snd.integrable_comp h4, (snd.integral_comp h4.aestronglyMeasurable).trans_le
      (h5.trans (by linarith))⟩
  · refine indep_pull snd (h1 i).1 (h1 j).1 ?_
    have a := box_indep hN (sites_disjoint hl hr x hij) (S : Time)
      (y := y i + l) (y' := y i) (z := y j + l) (z' := y j) (r := r)
      (fun _ => sites_right) (fun _ => sites_left) (fun _ => sites_right) (fun _ => sites_left)
    exact a.comp (measurable_id.div_const √(l : ℝ)) (measurable_id.div_const √(l : ℝ))

/-- One constant for the flat and the stationary moments. -/
lemma Upright.Age.common_moments (h : Upright.FlatMoments.{u})
    (h' : Upright.Spatial.ProfileMoments.{u}) : ∃ F : ℝ → ℝ, Moments.{u} F ∧
      ∀ σ : Gaussian.Law, UprightProfile.{u} σ → Roughness σ F := by
  choose! C C0 hC using h
  obtain ⟨_, _, h'⟩ := h'
  choose! C' C0' hC' using h'
  refine ⟨fun p => max (C p) (C' p), fun p hp Ω _ P _ N hN t ht j hj => ?_,
    fun σ hσ p hp n hn => ?_⟩
  · obtain ⟨h1, h2⟩ := hC p hp Ω P N hN t ht j hj
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · obtain ⟨h1, -, -, h2⟩ := hC' p hp σ hσ.1 hσ.2 n hn
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

/-- **I16b.** -/
theorem uprightSquares : UprightSquares.{u} := by
  intro hf hp hi σ hσ
  obtain ⟨F, hF, hP⟩ := common_moments hf hp
  obtain ⟨g, -, ⟨-, b, hb⟩, -, hi⟩ := hi
  obtain ⟨⟨C, c, t₀, hC, hc, h1, tails⟩, -, ⟨C', t₁, hC', -, grad⟩,
    ⟨a, k, -, s₀, ha, hk, -, hs, ratio, -⟩⟩ := hi b hb
  have pos : ∀ t, 0 < t → 0 < b t := hb.1
  have hc' (z : ℝ) : C * Real.exp (-(c * z)) ≤ max C C' * Real.exp (-(c * z)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine blocks (v := g 0) (C := max C C') (t₀ := max t₀ t₁) hσ hb
    (lower_power ha hk hs pos ratio) hF (hP σ hσ)
    (lt_max_of_lt_left hC) hc (fun s₀ h0 Ω _ P _ N hN => ?_) fun Ω _ P _ N hN t ht => ?_
  · refine slab_tails (t₀ := t₀) hN ((le_max_left _ _).trans h0) fun Ω _ P _ N hN T hT z hz => ?_
    obtain ⟨h1, h2⟩ := tails Ω P N hN T hT z hz
    exact ⟨fun J hJ => (h1 J hJ).trans (hc' z), fun r hr => (h2 r hr).trans (hc' z)⟩
  · have t1 : t₁ ≤ (t : ℝ) := (le_max_right _ _).trans ht
    have t0 : (0 : ℝ) < t := by linarith [(le_max_left t₀ t₁).trans ht]
    obtain ⟨h1, h2⟩ := grad σ hσ.1 hσ.2 Ω P N hN t t1
    exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (pos t t0).le)⟩

end TetrominoDeposition.Sh
