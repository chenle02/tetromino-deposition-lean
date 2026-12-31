/-
Le Chen. P:sh-chord B2. Shortfalls, second moments and a real target for each block. Adapted
from Cell/Edge/JoinMoments. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Windows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Edge (meas_dep meas_dep_set mp_integral mp_lintegral slice_bound)

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-! ### Blocks -/

section Block

variable (k : Kit) (v0 : ℝ) (typ : ℕ → Bool)

lemma blk_nonneg (n : ℕ) : ∀ (a : Time) (y : ℤ) (f : Film), 0 ≤ (k.blk v0 typ n a y f).2 := by
  induction n with
  | zero => intros; simp [Kit.blk]
  | succ n ih =>
    intro a y f
    exact add_nonneg (ih _ _ _) (k.sf_nonneg v0 _ _)

/-- The block at offset 0 and output 0, peeled at its earliest window. -/
lemma blk_succ_zero (n : ℕ) (g : Film) :
    k.blk v0 typ (n + 1) 0 0 g =
      ((k.blk v0 typ n 0 0 (late k.l g)).1 +
          k.ch (typ n) (roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)),
        (k.blk v0 typ n 0 0 (late k.l g)).2 +
          k.sf v0 (typ n) (roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g))) := by
  have h := blk_late k v0 typ n k.l 0 0 g
  rw [add_zero] at h
  simp only [Kit.blk, zero_add, h, excerpt, late_zero]

lemma blkGood_succ_zero (n : ℕ) (g : Film) :
    k.blkGood v0 typ (n + 1) 0 0 g ↔
      k.blkGood v0 typ n 0 0 (late k.l g) ∧
        roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g) ∈ k.goodSet (typ n) := by
  have h := blk_late k v0 typ n k.l 0 0 g
  have h' := blkGood_late k v0 typ n k.l 0 0 g
  rw [add_zero] at h h'
  simp only [Kit.blkGood, zero_add, h, h', excerpt, late_zero]

variable (hc : Inputs μ ρ frames labels) (hch : ∀ b, Measurable (k.ch b))
  (hwt : ∀ b, Measurable (k.wt b))
include hc hch hwt

lemma blk_skew (n : ℕ) :
    MeasurePreserving (fun g => (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)))
      ρ (ρ.prod (pastLaw ρ k.l)) :=
  skew_mp hc k.l (K := fun G => -(k.blk v0 typ n 0 0 G).1)
    ((measurable_of_countable (fun z : ℤ => -z)).comp (blk_meas k v0 typ hch hwt n 0 0).1)

/-- The expected shortfall of a block is at most n times that of one window. -/
theorem blk_sf {c : ℝ≥0∞} (hS : ∀ b, ∫⁻ G, ENNReal.ofReal (k.sf v0 b (early k.l G)) ∂ρ ≤ c) :
    ∀ n, ∫⁻ g, ENNReal.ofReal (k.blk v0 typ n 0 0 g).2 ∂ρ ≤ n * c := by
  intro n
  induction n with
  | zero => simp [Kit.blk]
  | succ n ih =>
    have hm := blk_meas k v0 typ hch hwt n 0 0
    have hΨ := blk_skew k v0 typ hc hch hwt n
    set F : Film × Film → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (k.blk v0 typ n 0 0 p.1).2 + ENNReal.ofReal (k.sf v0 (typ n) p.2) with hF
    have hFm : Measurable F :=
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst)).add
        (ENNReal.measurable_ofReal.comp ((sf_meas k v0 hwt _).comp measurable_snd))
    have e1 : (fun g => ENNReal.ofReal (k.blk v0 typ (n + 1) 0 0 g).2) =
        fun g => F (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)) := by
      funext g
      rw [blk_succ_zero, hF]
      exact ENNReal.ofReal_add (blk_nonneg k v0 typ n _ _ _) (k.sf_nonneg v0 _ _)
    rw [e1, hΨ.lintegral_comp hFm, hF]
    beta_reduce
    rw [lintegral_add_left (f := fun p : Film × Film => ENNReal.ofReal (k.blk v0 typ n 0 0 p.1).2)
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst))]
    have e2 : ∫⁻ p : Film × Film, ENNReal.ofReal (k.blk v0 typ n 0 0 p.1).2 ∂(ρ.prod (pastLaw ρ k.l)) =
        ∫⁻ G, ENNReal.ofReal (k.blk v0 typ n 0 0 G).2 ∂ρ :=
      mp_lintegral measurePreserving_fst (g := fun G => ENNReal.ofReal (k.blk v0 typ n 0 0 G).2)
        (ENNReal.measurable_ofReal.comp hm.2.1)
    have e3 : ∫⁻ p : Film × Film, ENNReal.ofReal (k.sf v0 (typ n) p.2) ∂(ρ.prod (pastLaw ρ k.l)) =
        ∫⁻ G, ENNReal.ofReal (k.sf v0 (typ n) (early k.l G)) ∂ρ := by
      rw [mp_lintegral measurePreserving_snd (g := fun e => ENNReal.ofReal (k.sf v0 (typ n) e))
        (ENNReal.measurable_ofReal.comp (sf_meas k v0 hwt (typ n)))]
      exact (mp_lintegral (save_early ρ k.l) (g := fun e => ENNReal.ofReal (k.sf v0 (typ n) e))
        (ENNReal.measurable_ofReal.comp (sf_meas k v0 hwt (typ n)))).symm
    rw [e2, e3]
    calc _ ≤ (n : ℝ≥0∞) * c + c := add_le_add ih (hS _)
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * c := by push_cast; ring

/-- Every window of a block is good, almost surely. -/
theorem blk_good (hG : ∀ b, pastLaw ρ k.l (k.goodSet b)ᶜ = 0) :
    ∀ n, ρ {g | ¬ k.blkGood v0 typ n 0 0 g} = 0 := by
  intro n
  induction n with
  | zero => simp [Kit.blkGood]
  | succ n ih =>
    have hΨ := blk_skew k v0 typ hc hch hwt n
    have hsub : {g | ¬ k.blkGood v0 typ (n + 1) 0 0 g} ⊆
        late k.l ⁻¹' {G | ¬ k.blkGood v0 typ n 0 0 G} ∪
          (fun g => (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g))) ⁻¹'
            (Set.univ ×ˢ (k.goodSet (typ n))ᶜ) := by
      intro g hg
      simp only [Set.mem_ofPred_eq, blkGood_succ_zero, not_and_or] at hg
      rcases hg with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Set.mem_univ _, h⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
    rw [(late_mp hc k.l).measure_preimage (show MeasurableSet {G | ¬ k.blkGood v0 typ n 0 0 G} from
        (blk_meas k v0 typ hch hwt n 0 0).2.2.compl).nullMeasurableSet,
      hΨ.measure_preimage (MeasurableSet.univ.prod
        (kit_goodSet_meas k hch hwt _).compl).nullMeasurableSet,
      Measure.prod_prod, ih, hG]
    simp

/-- The displacement of a block minus the sum of the means has second moment at most n V. -/
theorem blk_var (m : Bool → ℝ) {V : ℝ}
    (hi : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ)) ρ)
    (hi2 : ∀ b, Integrable (fun G => ((k.ch b (early k.l G) : ℝ) - m b) ^ 2) ρ)
    (hm : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ∂ρ = m b)
    (hV : ∀ b, ∫ G, ((k.ch b (early k.l G) : ℝ) - m b) ^ 2 ∂ρ ≤ V) :
    ∀ n, Integrable (fun g => ((k.blk v0 typ n 0 0 g).1 : ℝ) - ∑ j ∈ range n, m (typ j)) ρ ∧
      Integrable (fun g => (((k.blk v0 typ n 0 0 g).1 : ℝ) - ∑ j ∈ range n, m (typ j)) ^ 2) ρ ∧
      ∫ g, (((k.blk v0 typ n 0 0 g).1 : ℝ) - ∑ j ∈ range n, m (typ j)) ^ 2 ∂ρ ≤ n * V := by
  have hc' : ∀ b, Measurable fun G => (k.ch b (early k.l G) : ℝ) := fun b =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((hch b).comp (early_meas _))
  have hcz : ∀ b, Measurable fun e => (k.ch b e : ℝ) := fun b =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hch b)
  -- the window part under the past law
  have wi : ∀ b, Integrable (fun e => (k.ch b e : ℝ) - m b) (pastLaw ρ k.l) := fun b =>
    ((save_early ρ k.l).integrable_comp (g := fun e => (k.ch b e : ℝ) - m b)
      ((hcz b).sub measurable_const).aestronglyMeasurable).mp ((hi b).sub (integrable_const (m b)))
  have wi2 : ∀ b, Integrable (fun e => ((k.ch b e : ℝ) - m b) ^ 2) (pastLaw ρ k.l) := fun b =>
    ((save_early ρ k.l).integrable_comp (g := fun e => ((k.ch b e : ℝ) - m b) ^ 2)
      (((hcz b).sub measurable_const).pow_const 2).aestronglyMeasurable).mp (hi2 b)
  have wm : ∀ b, ∫ e, ((k.ch b e : ℝ) - m b) ∂(pastLaw ρ k.l) = 0 := fun b => by
    rw [← mp_integral (save_early ρ k.l) (g := fun e => (k.ch b e : ℝ) - m b)
      ((hcz b).sub measurable_const)]
    rw [integral_sub (hi b) (integrable_const _), hm b]
    simp
  have wV : ∀ b, ∫ e, ((k.ch b e : ℝ) - m b) ^ 2 ∂(pastLaw ρ k.l) ≤ V := fun b => by
    rw [← mp_integral (save_early ρ k.l) (g := fun e => ((k.ch b e : ℝ) - m b) ^ 2)
      (((hcz b).sub measurable_const).pow_const 2)]
    exact hV b
  intro n
  induction n with
  | zero => simp [Kit.blk]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hmeas := blk_meas k v0 typ hch hwt n 0 0
    have hΨ := blk_skew k v0 typ hc hch hwt n
    set A : Film → ℝ := fun G => ((k.blk v0 typ n 0 0 G).1 : ℝ) - ∑ j ∈ range n, m (typ j)
    set C : Film → ℝ := fun e => (k.ch (typ n) e : ℝ) - m (typ n)
    have hA : Measurable A :=
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hmeas.1).sub measurable_const
    have hC : Measurable C := (hcz _).sub measurable_const
    have e1 : (fun g => ((k.blk v0 typ (n + 1) 0 0 g).1 : ℝ) - ∑ j ∈ range (n + 1), m (typ j)) =
        fun g => (fun p : Film × Film => A p.1 + C p.2)
          (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)) := by
      funext g
      rw [blk_succ_zero, Finset.sum_range_succ]
      simp only [A, C]
      push_cast
      ring
    have hAC : Measurable fun p : Film × Film => A p.1 + C p.2 :=
      (hA.comp measurable_fst).add (hC.comp measurable_snd)
    have pA : Integrable (fun p : Film × Film => A p.1) (ρ.prod (pastLaw ρ k.l)) :=
      (measurePreserving_fst).integrable_comp_of_integrable i1
    have pA2 : Integrable (fun p : Film × Film => A p.1 ^ 2) (ρ.prod (pastLaw ρ k.l)) :=
      (measurePreserving_fst).integrable_comp_of_integrable (f := Prod.fst) (g := fun G => A G ^ 2) i2
    have pC : Integrable (fun p : Film × Film => C p.2) (ρ.prod (pastLaw ρ k.l)) :=
      (measurePreserving_snd).integrable_comp_of_integrable (wi _)
    have pC2 : Integrable (fun p : Film × Film => C p.2 ^ 2) (ρ.prod (pastLaw ρ k.l)) :=
      (measurePreserving_snd).integrable_comp_of_integrable (f := Prod.snd) (g := fun e => C e ^ 2)
        (wi2 _)
    have pAC : Integrable (fun p : Film × Film => A p.1 * C p.2) (ρ.prod (pastLaw ρ k.l)) :=
      i1.mul_prod (wi _)
    have hsq : (fun p : Film × Film => (A p.1 + C p.2) ^ 2) =
        fun p => A p.1 ^ 2 + 2 * (A p.1 * C p.2) + C p.2 ^ 2 := by
      funext p; ring
    have pS : Integrable (fun p : Film × Film => (A p.1 + C p.2) ^ 2) (ρ.prod (pastLaw ρ k.l)) := by
      rw [hsq]; exact (pA2.add (pAC.const_mul 2)).add pC2
    have e1sq : (fun g => (((k.blk v0 typ (n + 1) 0 0 g).1 : ℝ) -
        ∑ j ∈ range (n + 1), m (typ j)) ^ 2) =
        fun g => (fun p : Film × Film => (A p.1 + C p.2) ^ 2)
          (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)) := by
      funext g
      have h := congrFun e1 g
      simp only at h
      simp only [h]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      exact hΨ.integrable_comp_of_integrable (g := fun p : Film × Film => A p.1 + C p.2) (pA.add pC)
    · rw [e1sq]
      exact hΨ.integrable_comp_of_integrable (g := fun p : Film × Film => (A p.1 + C p.2) ^ 2) pS
    · rw [e1sq]
      rw [mp_integral hΨ (g := fun p : Film × Film => (A p.1 + C p.2) ^ 2) (hAC.pow_const 2), hsq,
        integral_add (f := fun p : Film × Film => A p.1 ^ 2 + 2 * (A p.1 * C p.2))
          (g := fun p => C p.2 ^ 2) (pA2.add (pAC.const_mul 2)) pC2,
        integral_add (f := fun p : Film × Film => A p.1 ^ 2) (g := fun p => 2 * (A p.1 * C p.2))
          pA2 (pAC.const_mul 2),
        integral_const_mul, integral_prod_mul A C, wm, mul_zero, mul_zero, add_zero]
      have q1 : ∫ p : Film × Film, A p.1 ^ 2 ∂(ρ.prod (pastLaw ρ k.l)) = ∫ G, A G ^ 2 ∂ρ :=
        mp_integral measurePreserving_fst (g := fun G => A G ^ 2) (hA.pow_const 2)
      have q2 : ∫ p : Film × Film, C p.2 ^ 2 ∂(ρ.prod (pastLaw ρ k.l)) =
          ∫ e, C e ^ 2 ∂(pastLaw ρ k.l) :=
        mp_integral measurePreserving_snd (g := fun e => C e ^ 2) (hC.pow_const 2)
      rw [q1, q2]
      have := wV (typ n)
      push_cast
      linarith

/-- By Chebyshev's inequality the remaining displacement misses a test with probability at
most the second moment over the square of the test. -/
theorem blk_cheb (m : Bool → ℝ) {V : ℝ}
    (hi : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ)) ρ)
    (hi2 : ∀ b, Integrable (fun G => ((k.ch b (early k.l G) : ℝ) - m b) ^ 2) ρ)
    (hm : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ∂ρ = m b)
    (hV : ∀ b, ∫ G, ((k.ch b (early k.l G) : ℝ) - m b) ^ 2 ∂ρ ≤ V)
    (n : ℕ) (d : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ρ {g | θ < |d - (k.blk v0 typ n 0 0 g).1|} ≤
      ENNReal.ofReal ((2 * (d - ∑ j ∈ range n, m (typ j)) ^ 2 + 2 * (n * V)) / θ ^ 2) := by
  obtain ⟨i1, i2, i3⟩ := blk_var k v0 typ hc hch hwt m hi hi2 hm hV n
  set m₀ := ∑ j ∈ range n, m (typ j)
  set Z : Film → ℝ := fun g => ((k.blk v0 typ n 0 0 g).1 : ℝ) - m₀
  set Y : Film → ℝ := fun g => 2 * (d - m₀) ^ 2 + 2 * Z g ^ 2
  have hY : Integrable Y ρ := (integrable_const _).add (i2.const_mul 2)
  have hYn : 0 ≤ᵐ[ρ] Y := Filter.Eventually.of_forall fun g => by positivity
  have hsub : {g | θ < |d - (k.blk v0 typ n 0 0 g).1|} ⊆ {g | θ ^ 2 ≤ Y g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 : θ ^ 2 ≤ (d - (k.blk v0 typ n 0 0 g).1) ^ 2 := by
      rw [← sq_abs (d - _)]
      exact pow_le_pow_left₀ hθ.le hg.le 2
    have h2 : (d - (k.blk v0 typ n 0 0 g).1) ^ 2 ≤ Y g := by
      simp only [Y, Z]
      nlinarith [sq_nonneg (d - m₀ + (((k.blk v0 typ n 0 0 g).1 : ℝ) - m₀))]
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hYn hY (θ ^ 2)
  have hint : ∫ g, Y g ∂ρ ≤ 2 * (d - m₀) ^ 2 + 2 * (n * V) := by
    simp only [Y]
    rw [integral_add (integrable_const _) (i2.const_mul 2), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := integral_const_mul (μ := ρ) (2:ℝ) (fun g => (((k.blk v0 typ n 0 0 g).1 : ℝ) - m₀) ^ 2)
    linarith
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hreal : ρ.real {g | θ ^ 2 ≤ Y g} ≤ (2 * (d - m₀) ^ 2 + 2 * (n * V)) / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]; linarith
  calc ρ {g | θ < |d - (k.blk v0 typ n 0 0 g).1|} ≤ ρ {g | θ ^ 2 ≤ Y g} := measure_mono hsub
    _ = ENNReal.ofReal (ρ.real {g | θ ^ 2 ≤ Y g}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Block

end TetrominoDeposition.Sh.ChordEdge.Joining
