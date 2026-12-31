/-
Le Chen. The edge chord, module 7 (joining), part 2: the laws of blocks and chains of windows
(expected shortfalls, null bad sets, the conditional mean and variance of a block, Chebyshev
for one level). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.JoinChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

section Tools

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

lemma mp_integral {f : X → Y} (hf : MeasurePreserving f μ ν) {g : Y → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hg.aestronglyMeasurable),
    hf.map_eq]

lemma mp_lintegral {f : X → Y} (hf : MeasurePreserving f μ ν) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (f x) ∂μ = ∫⁻ y, g y ∂ν := hf.lintegral_comp hg

/-- A measure preserving map into a product, and a set whose slices are small. -/
lemma slice_bound {Z : Type*} [MeasurableSpace Z] {π : Measure Z} [SFinite π] [SFinite ν]
    {Ψ : X → Y × Z} (hΨ : MeasurePreserving Ψ μ (ν.prod π)) {S : Set (Y × Z)}
    (hS : MeasurableSet S) {ε : ℝ≥0∞} (hsl : ∀ G, π (Prod.mk G ⁻¹' S) ≤ ε) [IsProbabilityMeasure ν] :
    μ (Ψ ⁻¹' S) ≤ ε := by
  rw [hΨ.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  calc ∫⁻ G, π (Prod.mk G ⁻¹' S) ∂ν ≤ ∫⁻ _G, ε ∂ν := lintegral_mono hsl
    _ = ε := by simp

end Tools

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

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
  simp only [Kit.blk, zero_add, h, excerpt_zero']

lemma blkGood_succ_zero (n : ℕ) (g : Film) :
    k.blkGood v0 typ (n + 1) 0 0 g ↔
      k.blkGood v0 typ n 0 0 (late k.l g) ∧
        roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g) ∈ k.goodSet (typ n) := by
  have h := blk_late k v0 typ n k.l 0 0 g
  have h' := blkGood_late k v0 typ n k.l 0 0 g
  rw [add_zero] at h h'
  simp only [Kit.blkGood, zero_add, h, h', excerpt_zero']

variable (hc : MarkedClocks α ρ frames flags) (hch : ∀ b, Measurable (k.ch b))
  (hwt : ∀ b, Measurable (k.wt b))
include hc hch hwt

lemma blk_skew (n : ℕ) :
    MeasurePreserving (fun g => (late k.l g, roll (-(k.blk v0 typ n 0 0 (late k.l g)).1) (early k.l g)))
      ρ (ρ.prod (pastLaw ρ k.l)) :=
  skew_mp hc k.l (K := fun G => -(k.blk v0 typ n 0 0 G).1)
    ((measurable_of_countable (fun z : ℤ => -z)).comp (blk_meas k v0 typ hch hwt n 0 0).1)

/-- Expected shortfall of a block: at most n times that of one window. -/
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

/-- The conditional mean and variance of a block: the displacement minus the sum of the
means has second moment at most n V. -/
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

/-- Chebyshev for one level: the remaining displacement misses a test with probability at
most the second moment over the square of the test. -/
theorem blk_cheb (m : Bool → ℝ) {V : ℝ}
    (hi : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ)) ρ)
    (hi2 : ∀ b, Integrable (fun G => ((k.ch b (early k.l G) : ℝ) - m b) ^ 2) ρ)
    (hm : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ∂ρ = m b)
    (hV : ∀ b, ∫ G, ((k.ch b (early k.l G) : ℝ) - m b) ^ 2 ∂ρ ≤ V)
    (n : ℕ) (d : ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ρ {g | θ < |(d : ℝ) - (k.blk v0 typ n 0 0 g).1|} ≤
      ENNReal.ofReal ((2 * ((d : ℝ) - ∑ j ∈ range n, m (typ j)) ^ 2 + 2 * (n * V)) / θ ^ 2) := by
  obtain ⟨i1, i2, i3⟩ := blk_var k v0 typ hc hch hwt m hi hi2 hm hV n
  set μ := ∑ j ∈ range n, m (typ j)
  set Z : Film → ℝ := fun g => ((k.blk v0 typ n 0 0 g).1 : ℝ) - μ
  set Y : Film → ℝ := fun g => 2 * ((d : ℝ) - μ) ^ 2 + 2 * Z g ^ 2
  have hY : Integrable Y ρ := (integrable_const _).add (i2.const_mul 2)
  have hYn : 0 ≤ᵐ[ρ] Y := Filter.Eventually.of_forall fun g => by positivity
  have hsub : {g | θ < |(d : ℝ) - (k.blk v0 typ n 0 0 g).1|} ⊆ {g | θ ^ 2 ≤ Y g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 : θ ^ 2 ≤ ((d : ℝ) - (k.blk v0 typ n 0 0 g).1) ^ 2 := by
      rw [← sq_abs ((d : ℝ) - _)]
      exact pow_le_pow_left₀ hθ.le hg.le 2
    have h2 : ((d : ℝ) - (k.blk v0 typ n 0 0 g).1) ^ 2 ≤ Y g := by
      simp only [Y, Z]
      nlinarith [sq_nonneg ((d : ℝ) - μ + (((k.blk v0 typ n 0 0 g).1 : ℝ) - μ))]
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hYn hY (θ ^ 2)
  have hint : ∫ g, Y g ∂ρ ≤ 2 * ((d : ℝ) - μ) ^ 2 + 2 * (n * V) := by
    simp only [Y]
    rw [integral_add (integrable_const _) (i2.const_mul 2), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := integral_const_mul (μ := ρ) (2:ℝ) (fun g => (((k.blk v0 typ n 0 0 g).1 : ℝ) - μ) ^ 2)
    linarith
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hreal : ρ.real {g | θ ^ 2 ≤ Y g} ≤ (2 * ((d : ℝ) - μ) ^ 2 + 2 * (n * V)) / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]; linarith
  calc ρ {g | θ < |(d : ℝ) - (k.blk v0 typ n 0 0 g).1|} ≤ ρ {g | θ ^ 2 ≤ Y g} := measure_mono hsub
    _ = ENNReal.ofReal (ρ.real {g | θ ^ 2 ≤ Y g}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Block

/-! ### Chains -/

section Chain

variable (P : Plan)

lemma pc_nonneg (j : ℕ) : ∀ (a : Time) (f : Film), 0 ≤ (P.pc j a f).2 := by
  induction j with
  | zero => intros; simp [Plan.pc]
  | succ j ih =>
    intro a f
    exact add_nonneg (ih _ _) (blk_nonneg _ _ _ _ _ _ _)

/-- The chain at offset 0, peeled at its earliest level. -/
lemma pc_succ_zero (j : ℕ) (g : Film) :
    P.pc (j + 1) 0 g =
      let K := (P.pc j 0 (late (P.dur j) g)).1
      let e := roll (-K) (early (P.dur j) g)
      (K + ((P.kit j).blk P.v0 (P.typ j (P.x - K)) (P.nn j) 0 0 e).1,
        (P.pc j 0 (late (P.dur j) g)).2 +
          ((P.kit j).blk P.v0 (P.typ j (P.x - K)) (P.nn j) 0 0 e).2) := by
  have h := pc_late P j (P.dur j) 0 g
  rw [add_zero] at h
  simp only [Plan.pc, zero_add, h]
  set K := (P.pc j (P.dur j) g).1
  rw [blk_roll _ _ _ _ 0 K g, ← blk_early _ _ _ _ 0 (P.dur j) 0 (roll (-K) g)
    (by rw [zero_add]; rfl), ← roll_early]

lemma pcGood_succ_zero (j : ℕ) (g : Film) :
    P.pcGood (j + 1) 0 g ↔
      P.pcGood j 0 (late (P.dur j) g) ∧
        (P.kit j).blkGood P.v0 (P.typ j (P.x - (P.pc j 0 (late (P.dur j) g)).1)) (P.nn j) 0 0
          (roll (-(P.pc j 0 (late (P.dur j) g)).1) (early (P.dur j) g)) := by
  have h := pc_late P j (P.dur j) 0 g
  have h' := pcGood_late P j (P.dur j) 0 g
  rw [add_zero] at h h'
  simp only [Plan.pcGood, zero_add, h, h']
  set K := (P.pc j (P.dur j) g).1
  rw [blkGood_roll _ _ _ _ 0 K g, ← blkGood_early _ _ _ _ 0 (P.dur j) 0 (roll (-K) g)
    (by rw [zero_add]; rfl), ← roll_early]

variable (hc : MarkedClocks α ρ frames flags) (hch : ∀ i b, Measurable ((P.kit i).ch b))
  (hwt : ∀ i b, Measurable ((P.kit i).wt b))
include hc hch hwt

lemma pc_skew (j : ℕ) :
    MeasurePreserving (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
      (early (P.dur j) g))) ρ (ρ.prod (pastLaw ρ (P.dur j))) :=
  skew_mp hc (P.dur j) (K := fun G => -(P.pc j 0 G).1)
    ((measurable_of_countable (fun z : ℤ => -z)).comp (pc_meas P hch hwt j 0).1)

/-- Expected shortfall of a chain. -/
theorem pc_sf {c : ℕ → ℝ≥0∞} :
    ∀ j, (∀ i < j, ∀ b, ∫⁻ G, ENNReal.ofReal ((P.kit i).sf P.v0 b (early (P.kit i).l G)) ∂ρ ≤ c i) →
      ∫⁻ g, ENNReal.ofReal (P.pc j 0 g).2 ∂ρ ≤ ∑ i ∈ range j, (P.nn i : ℝ≥0∞) * c i := by
  intro j
  induction j with
  | zero => intro; simp [Plan.pc]
  | succ j ih' =>
    intro hS
    have ih := ih' fun i hi => hS i (Nat.lt_succ_of_lt hi)
    have hm := pc_meas P hch hwt j 0
    have hΨ := pc_skew P hc hch hwt j
    have hb := fun (z : ℤ) =>
      blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
    set F : Film × Film → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (P.pc j 0 p.1).2 + ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2 with hF
    have hB2 : Measurable fun p : Film × Film => ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2 :=
      ENNReal.measurable_ofReal.comp (meas_dep (K := fun p : Film × Film => (P.pc j 0 p.1).1)
        (hm.1.comp measurable_fst)
        (F := fun z p => ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2).2)
        fun z => (hb z).2.1.comp measurable_snd)
    have hFm : Measurable F :=
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst)).add hB2
    have e1 : (fun g => ENNReal.ofReal (P.pc (j + 1) 0 g).2) =
        fun g => F (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1) (early (P.dur j) g)) := by
      funext g
      rw [pc_succ_zero, hF]
      exact ENNReal.ofReal_add (pc_nonneg P j _ _) (blk_nonneg _ _ _ _ _ _ _)
    rw [e1, hΨ.lintegral_comp hFm, hF]
    beta_reduce
    rw [lintegral_add_left (f := fun p : Film × Film => ENNReal.ofReal (P.pc j 0 p.1).2)
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst))]
    have e2 : ∫⁻ p : Film × Film, ENNReal.ofReal (P.pc j 0 p.1).2 ∂(ρ.prod (pastLaw ρ (P.dur j))) =
        ∫⁻ G, ENNReal.ofReal (P.pc j 0 G).2 ∂ρ :=
      mp_lintegral measurePreserving_fst (g := fun G => ENNReal.ofReal (P.pc j 0 G).2)
        (ENNReal.measurable_ofReal.comp hm.2.1)
    have e3 : ∫⁻ p : Film × Film, ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2
          ∂(ρ.prod (pastLaw ρ (P.dur j))) ≤ (P.nn j : ℝ≥0∞) * c j := by
      rw [lintegral_prod _ hB2.aemeasurable]
      refine (lintegral_mono fun G => ?_).trans (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
      show _ ≤ (P.nn j : ℝ≥0∞) * c j
      set z := (P.pc j 0 G).1
      have hz := (hb z).2.1
      dsimp only
      rw [← mp_lintegral (save_early ρ (P.dur j))
        (g := fun e => ENNReal.ofReal ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).2)
        (ENNReal.measurable_ofReal.comp hz)]
      have e4 : ∀ g, (P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 (early (P.dur j) g) =
          (P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g := fun g =>
        blk_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)
      simp only [e4]
      exact blk_sf (P.kit j) P.v0 (P.typ j (P.x - z)) hc (hch j) (hwt j) (hS j (Nat.lt_succ_self j))
        (P.nn j)
    rw [e2, Finset.sum_range_succ]
    exact add_le_add ih e3

/-- Every window of a chain is good, almost surely. -/
theorem pc_good :
    ∀ j, (∀ i < j, ∀ b, pastLaw ρ (P.kit i).l ((P.kit i).goodSet b)ᶜ = 0) →
      ρ {g | ¬ P.pcGood j 0 g} = 0 := by
  intro j
  induction j with
  | zero => intro; simp [Plan.pcGood]
  | succ j ih' =>
    intro hG
    have ih := ih' fun i hi => hG i (Nat.lt_succ_of_lt hi)
    have hm := pc_meas P hch hwt j 0
    have hΨ := pc_skew P hc hch hwt j
    have hb := fun (z : ℤ) =>
      blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
    set S : Set (Film × Film) := {p | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1))
      (P.nn j) 0 0 p.2}
    have hS : MeasurableSet S :=
      (meas_dep_set (K := fun p : Film × Film => (P.pc j 0 p.1).1) (hm.1.comp measurable_fst)
        (S := fun z => {p : Film × Film | (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2})
        fun z => measurable_snd (hb z).2.2).compl
    have hsub : {g | ¬ P.pcGood (j + 1) 0 g} ⊆
        late (P.dur j) ⁻¹' {G | ¬ P.pcGood j 0 G} ∪
          (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
            (early (P.dur j) g))) ⁻¹' S := by
      intro g hg
      simp only [Set.mem_ofPred_eq, pcGood_succ_zero, not_and_or] at hg
      rcases hg with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
    rw [(late_mp hc (P.dur j)).measure_preimage (show MeasurableSet {G | ¬ P.pcGood j 0 G} from
      hm.2.2.compl).nullMeasurableSet, ih, zero_add]
    refine le_of_le_of_eq (slice_bound hΨ hS (ε := 0) fun G => ?_) rfl
    set z := (P.pc j 0 G).1
    have e : Prod.mk G ⁻¹' S = {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} :=
      rfl
    rw [e, ← (save_early ρ (P.dur j)).measure_preimage (show MeasurableSet
      {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} from
        (hb z).2.2.compl).nullMeasurableSet]
    have e2 : early (P.dur j) ⁻¹' {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} =
        {g | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [blkGood_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)]
    rw [e2, blk_good (P.kit j) P.v0 _ hc (hch j) (hwt j) (hG j (Nat.lt_succ_self j)) (P.nn j)]

/-- One level transition: if the remaining displacement passes the test of level j, the
test after level j fails with probability at most ε. -/
theorem pc_step (j : ℕ) {θ θ' : ℝ} {ε : ℝ≥0∞}
    (hε : ∀ d : ℤ, |(d : ℝ)| ≤ θ →
      ρ {g | θ' < |(d : ℝ) - ((P.kit j).blk P.v0 (P.typ j d) (P.nn j) 0 0 g).1|} ≤ ε) :
    ρ {g | |(P.x : ℝ) - (P.pc j 0 (late (P.dur j) g)).1| ≤ θ ∧
      θ' < |(P.x : ℝ) - (P.pc (j + 1) 0 g).1|} ≤ ε := by
  have hm := pc_meas P hch hwt j 0
  have hΨ := pc_skew P hc hch hwt j
  have hb := fun (z : ℤ) =>
    blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
  set S : Set (Film × Film) := {p | |(P.x : ℝ) - (P.pc j 0 p.1).1| ≤ θ ∧
    θ' < |(P.x : ℝ) - ((P.pc j 0 p.1).1 +
      ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).1 : ℤ)|}
  have hKr : Measurable fun p : Film × Film => ((P.pc j 0 p.1).1 : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hm.1.comp measurable_fst)
  have m1 : Measurable fun p : Film × Film => |(P.x : ℝ) - (P.pc j 0 p.1).1| :=
    continuous_abs.measurable.comp (measurable_const.sub hKr)
  have m2 : Measurable fun p : Film × Film => |(P.x : ℝ) - ((P.pc j 0 p.1).1 +
      ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).1 : ℤ)| :=
    continuous_abs.measurable.comp (measurable_const.sub
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (meas_dep (K := fun p : Film × Film => (P.pc j 0 p.1).1) (hm.1.comp measurable_fst)
          (F := fun z p => z + ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2).1)
          fun z => measurable_const.add ((hb z).1.comp measurable_snd))))
  have hS : MeasurableSet S := (measurableSet_le m1 measurable_const).inter
    (measurableSet_lt measurable_const m2)
  have he : {g | |(P.x : ℝ) - (P.pc j 0 (late (P.dur j) g)).1| ≤ θ ∧
      θ' < |(P.x : ℝ) - (P.pc (j + 1) 0 g).1|} =
      (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
        (early (P.dur j) g))) ⁻¹' S := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, pc_succ_zero]
  rw [he]
  refine slice_bound hΨ hS fun G => ?_
  set z := (P.pc j 0 G).1
  by_cases hz : |(P.x : ℝ) - z| ≤ θ
  · have e : Prod.mk G ⁻¹' S =
        {e | θ' < |((P.x - z : ℤ) : ℝ) -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1|} := by
      ext e
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, z]
      push_cast
      constructor
      · rintro ⟨-, h⟩; convert h using 2; ring
      · intro h; exact ⟨hz, by convert h using 2; ring⟩
    have m3 : Measurable fun e => |((P.x - z : ℤ) : ℝ) -
        ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1| :=
      continuous_abs.measurable.comp (measurable_const.sub
        ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hb z).1))
    rw [e, ← (save_early ρ (P.dur j)).measure_preimage
      (measurableSet_lt measurable_const m3).nullMeasurableSet]
    have e2 : early (P.dur j) ⁻¹' {e | θ' < |((P.x - z : ℤ) : ℝ) -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1|} =
        {g | θ' < |((P.x - z : ℤ) : ℝ) -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g).1|} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [blk_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)]
    rw [e2]
    exact hε (P.x - z) (by push_cast; exact hz)
  · have e : Prod.mk G ⁻¹' S = ∅ := by
      ext e
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h; exact absurd h hz
    rw [e, measure_empty]; exact bot_le

end Chain

end TetrominoDeposition.Cell.Edge
