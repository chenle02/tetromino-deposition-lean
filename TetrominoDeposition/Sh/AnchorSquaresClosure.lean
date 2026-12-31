/-
Le Chen. T:sh-order, SQ3 unit W2 proved: adjacent squares of the stationary anchor profile.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Adjacent.Block
public import TetrominoDeposition.Sh.AnchorMixedTransfer.Common

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh

open Graphical Endgame Adjacent Cell.SquareBlocksProof

universe u

/-- The second clause, for one law σ served by the gradient bound. -/
theorem Adjacent.blocks {g b F : ℝ → ℝ} {σ : Gaussian.Law} {C c c₀ t₀ : ℝ}
    (hσ : AnchorProfile.{u} σ) (hI : AnchorInverse g b)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t)
    (hF : AnchorFlatMoments.{u} F) (hP : AnchorProfileMoments.{u} c₀ F) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) b C c t₀ ∧
        AnchorGradientBound P N σ b C t₀) : Cell.SquareBlocks.{u} σ := by
  intro K
  have _ := hσ.1.1
  obtain ⟨D, m₀, hD, hm₀, one⟩ := confined_block hI hg hF hC hc
    (fun Ω _ P _ N hN => (h Ω P N hN).1) t₀ K
  let E := C ^ ((2 : ℝ) / 7) * (256 * max (F (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1)
  have hE : 0 < E := by
    have : 0 < max (F (8 : ℕ) ^ ((8 : ℕ) : ℝ)) 1 := one_pos.trans_le (le_max_right _ _)
    positivity
  refine ⟨2 * (E + D), m₀, by positivity, hm₀, fun m hm l hl hlm x => ?_⟩
  obtain ⟨S, r, hS, hS0, hw, hr, one⟩ := one m hm l hl hlm
  obtain ⟨Ω, _, P, _, N, -, hN, -⟩ := Cell.bits_exist.{u} 1
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have pB := (hI.1 S S0).1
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
    obtain ⟨d1, d2⟩ := block_squares hP hF hσ hC (fun N' hN' => (h Ω P N' hN').2) hN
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

/-- **Unit W2.** -/
theorem anchorSquares : AnchorSquares.{u} := by
  intro hq
  refine ⟨flat_oscillation hq, fun hi hd σ hσ => ?_⟩
  obtain ⟨⟨c₀, -, F, -, -, -, -, hF, hP, -⟩, -⟩ := hq
  obtain ⟨g, b, hI, C, c, t₀, hC, hc, -, -, -, ν, n1, -, n2, h⟩ := hi
  obtain ⟨g', _, hg', -, -, ⟨a, k, _, s₀, ha, hk, -, hs, hr⟩, -⟩ := hd
  obtain ⟨Ω, _, P, _, N, -, hN, -⟩ := Cell.bits_exist.{u} 1
  obtain rfl : ν = σ := Transfer.law_eq hN n1 n2 hσ.1 hσ.2
  obtain rfl : g' = g := (hg' Ω P N hN).1.symm.trans (h Ω P N hN).1
  have root : Duration.Root g' b := fun t ht => ⟨(hI.1 t ht).1, (hI.1 t ht).2.1⟩
  exact blocks hσ hI (lower_power ha hk hs root (hr b root).1) hF hP hC hc
    fun Ω _ P _ N hN => (h Ω P N hN).2

end TetrominoDeposition.Sh
