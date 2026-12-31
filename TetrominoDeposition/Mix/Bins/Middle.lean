/-
Le Chen. The middle part of the path between two prescribed bins, for L:mix-bins, upper bound.
Blocks with two slopes in a fixed order are joined to one path. Its displacement is near the
prescribed one and its cost is near the dual cost, except with a probability that is
exponentially small in the number of blocks. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Blocks
public import TetrominoDeposition.Mix.Bins.Mean
public import TetrominoDeposition.Shells.Costs.MiddlePart

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Shells.Dual (phi)
open PathCost (pieceRecord pieceRecord_meas)

universe v

/-- The mean of a variable with an exponential moment. -/
lemma mean_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {θ A₀ : ℝ} (hθ : 0 < θ)
    {Z : S → ℝ} (hZ : AEStronglyMeasurable Z μ)
    (h₁ : Integrable (fun ω => Real.exp (θ * |Z ω|)) μ)
    (h₂ : ∫ ω, Real.exp (θ * |Z ω|) ∂μ ≤ A₀) : |∫ ω, Z ω ∂μ| ≤ A₀ / θ := by
  have h (ω : S) : θ * |Z ω| ≤ Real.exp (θ * |Z ω|) := by
    have := Real.add_one_le_exp (θ * |Z ω|)
    linarith
  have hi : Integrable (fun ω => θ * |Z ω|) μ := h₁.mono' (hZ.norm.const_mul θ)
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact h ω)
  refine abs_integral_le_integral_abs.trans ?_
  rw [le_div_iff₀ hθ, mul_comm, ← integral_const_mul]
  exact (integral_mono hi h₁ h).trans h₂

/-- The deviation bound with the mean of the mixture in place of the sum of the means. -/
theorem blocks_mixture {θ A₀ ε : ℝ} (hθ : 0 < θ) (hA : 0 < A₀) (hε : 0 < ε) :
    ∃ c n₀ : ℝ, 0 < c ∧ ∀ (S : Type*) [MeasurableSpace S] (X : Diagram S) (e h : ℝ), 0 ≤ e →
      0 ≤ h → ∀ (U : Bool → ℝ) (Y : Bool → ℝ × ℤ → ℝ), (∀ i, Measurable (Y i)) →
        (∀ i, Integrable (fun ω => Real.exp (θ * |Y i (first X h (U i) ω)|)) X.law ∧
          ∫ ω, Real.exp (θ * |Y i (first X h (U i) ω)|) ∂X.law ≤ A₀) →
        ∀ (l : ℝ) (n : ℕ) (y : ℤ), 0 ≤ l → l ≤ 1 → n₀ ≤ n →
          let σ : ℕ → Bool := fun j => decide (j < ⌊l * n⌋₊)
          X.law.real {ω | n * (l * (∫ ω, Y true (first X h (U true) ω) ∂X.law) +
              (1 - l) * (∫ ω, Y false (first X h (U false) ω) ∂X.law)) + 2 * n * ε ≤
            ∑ j ∈ Finset.range n, Y (σ j) (blockPick X e h n (fun j => U (σ j)) y ω j)} ≤
          Real.exp (-(c * n)) := by
  obtain ⟨c, hc, H⟩ := blocks_deviation hθ hA hε
  refine ⟨c, 2 * (A₀ / θ) / ε, hc, fun S _ X e h he hh U Y hY hZ l n y hl₀ hl₁ hn => ?_⟩
  intro σ
  have h1 := H S X e h he hh U Y hY hZ σ n y
  let a : Bool → ℝ := fun i => ∫ ω, Y i (first X h (U i) ω) ∂X.law
  have ha (i : Bool) : |a i| ≤ A₀ / θ :=
    mean_le hθ ((hY i).comp (first_meas X h (U i))).aestronglyMeasurable (hZ i).1 (hZ i).2
  have h2 := (abs_le.1 (Shells.Costs.pattern_mean hl₀ hl₁ ha n)).2
  rw [Fin.sum_univ_eq_sum_range (fun j => a (decide (j < ⌊l * n⌋₊)))] at h2
  have h3 := (div_le_iff₀ hε).1 hn
  refine (measureReal_mono fun ω hω => ?_).trans h1
  rw [mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ hω
  change ∑ j ∈ Finset.range n, a (σ j) + n * ε ≤ n * (l * a true + (1 - l) * a false) + 2 * n * ε
  linarith

/-- **The middle part.** From one output, over n blocks of duration m r, except with exponentially
small probability there is a path of nearly the prescribed displacement and nearly the dual cost.
The first length does not depend on the number of blocks. -/
theorem middle (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HT : UniformCostTilted.{v}) (HM : UniformTiltedMean.{v}) {Q ξ : ℝ} (hQ : 1 ≤ Q)
    (hξ : 0 < ξ) : ∃ (m : ℕ) (c n₀ r₀ : ℝ), 1 ≤ m ∧ 0 < c ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A w e : ℝ) (n : ℕ) (y : ℤ),
        r₀ ≤ r → IsScale X r A → |w| ≤ Q → 0 ≤ e → n₀ ≤ n →
          X.law.real {ω | ¬ ∃ (cs : List ℤ) (x q : ℤ),
            runs X ω e (e + n * (m * r)) cs x y q ∧
            |(x:ℝ) - y - n * m * w * A ^ 2| ≤ ξ * (n * m) * A ^ 2 ∧
            pathCost X (n * (m * r)) q ≤
              n * m * (r * phi X.speed (w * A ^ 2 / r)) + ξ * (n * m) * A} ≤
            3 * Real.exp (-(c * n)) := by
  have hξ3 : 0 < ξ / 3 := by positivity
  obtain ⟨m, θ, A₀, r₀, hm, hθ, hA₀, hr₀, H⟩ := two_slopes HS HP HT HM hQ hξ3
  obtain ⟨c, n₀, hc, D⟩ := blocks_mixture hθ hA₀ hξ3
  refine ⟨m, c, n₀, r₀, hm, hc, hr₀, fun S _ X r A w e n y hr hA hw he hn => ?_⟩
  obtain ⟨l, p, hl₀, hl₁, hmom, hdisp, hcost⟩ := H S X r A w hr hA hw
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hr0 : 0 < r := by linarith
  have hh : 0 ≤ (m:ℝ) * r := by positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  let U : Bool → ℝ := fun i => p i / A
  let σ : ℕ → Bool := fun j => decide (j < ⌊l * n⌋₊)
  let Y₁ : Bool → ℝ × ℤ → ℝ := fun _ q => (q.2 : ℝ) / A ^ 2
  let Y₂ : Bool → ℝ × ℤ → ℝ := fun _ q => -((q.2 : ℝ) / A ^ 2)
  let Y₃ : Bool → ℝ × ℤ → ℝ := fun i q => pickCost X (m * r) (U i) q / A
  have m₁ (i : Bool) : Measurable (Y₁ i) := offset_meas (A ^ 2)
  have m₂ (i : Bool) : Measurable (Y₂ i) := (offset_meas (A ^ 2)).neg
  have m₃ (i : Bool) : Measurable (Y₃ i) := (pickCost_meas X (m * r) (U i)).div_const A
  have key : ∀ Y : Bool → ℝ × ℤ → ℝ, (∀ i, Measurable (Y i)) →
      (∀ i ω, |Y i (first X (m * r) (U i) ω)| ≤
        |disp X (m * r) A (p i / A) ω| + |fee X (m * r) A (p i / A) ω|) →
      ∀ i, Integrable (fun ω => Real.exp (θ * |Y i (first X (m * r) (U i) ω)|)) X.law ∧
        ∫ ω, Real.exp (θ * |Y i (first X (m * r) (U i) ω)|) ∂X.law ≤ A₀ := by
    intro Y hY hle i
    obtain ⟨i₁, i₂⟩ := hmom i
    have h1 (ω : S) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle i ω) hθ.le)
    have h2 : Measurable fun ω => Real.exp (θ * |Y i (first X (m * r) (U i) ω)|) :=
      ((continuous_abs.measurable.comp ((hY i).comp (first_meas X _ _))).const_mul θ).exp
    have h3 := i₁.mono' h2.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h1 ω)
    exact ⟨h3, (integral_mono h3 i₁ h1).trans i₂⟩
  have p₁ := D S X e (m * r) he hh U Y₁ m₁
    (key Y₁ m₁ fun i ω => le_add_of_nonneg_right (abs_nonneg _)) l n y hl₀ hl₁ hn
  have p₂ := D S X e (m * r) he hh U Y₂ m₂
    (key Y₂ m₂ fun i ω => by
      simp only [Y₂, abs_neg]
      exact le_add_of_nonneg_right (abs_nonneg _)) l n y hl₀ hl₁ hn
  have p₃ := D S X e (m * r) he hh U Y₃ m₃
    (key Y₃ m₃ fun i ω => le_add_of_nonneg_left (abs_nonneg _)) l n y hl₀ hl₁ hn
  let P : S → ℕ → ℝ × ℤ := fun ω j => blockPick X e (m * r) n (fun j => U (σ j)) y ω j
  let a : Bool → ℝ := fun i => ∫ ω, disp X (m * r) A (p i / A) ω ∂X.law
  let b : Bool → ℝ := fun i => ∫ ω, fee X (m * r) A (p i / A) ω ∂X.law
  have e₂ (i : Bool) : ∫ ω, Y₂ i (first X (m * r) (U i) ω) ∂X.law = -a i := by
    simp only [Y₂, a, integral_neg]
    rfl
  rw [e₂, e₂] at p₂
  set E₁ := {ω | n * (l * a true + (1 - l) * a false) + 2 * n * (ξ / 3) ≤
    ∑ j ∈ Finset.range n, Y₁ (σ j) (P ω j)}
  set E₂ := {ω | n * (l * -a true + (1 - l) * -a false) + 2 * n * (ξ / 3) ≤
    ∑ j ∈ Finset.range n, Y₂ (σ j) (P ω j)}
  set E₃ := {ω | n * (l * b true + (1 - l) * b false) + 2 * n * (ξ / 3) ≤
    ∑ j ∈ Finset.range n, Y₃ (σ j) (P ω j)}
  have q₁ : X.law.real E₁ ≤ Real.exp (-(c * n)) := p₁
  have q₂ : X.law.real E₂ ≤ Real.exp (-(c * n)) := p₂
  have q₃ : X.law.real E₃ ≤ Real.exp (-(c * n)) := p₃
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (t := (E₁ ∪ E₂) ∪ E₃) ?_)).trans ((measureReal_union_le _ _).trans ?_)
  swap
  · have := measureReal_union_le (μ := X.law) E₁ E₂
    linarith
  filter_upwards [search_event X.clocks.1] with ω hω hbad
  by_contra hgood
  simp only [mem_union, not_or] at hgood
  obtain ⟨⟨g₁, g₂⟩, g₃⟩ := hgood
  have g₁ : ∑ j ∈ Finset.range n, Y₁ (σ j) (P ω j) <
    n * (l * a true + (1 - l) * a false) + 2 * n * (ξ / 3) := not_le.1 g₁
  have g₂ : ∑ j ∈ Finset.range n, Y₂ (σ j) (P ω j) <
    n * (l * -a true + (1 - l) * -a false) + 2 * n * (ξ / 3) := not_le.1 g₂
  have g₃ : ∑ j ∈ Finset.range n, Y₃ (σ j) (P ω j) <
    n * (l * b true + (1 - l) * b false) + 2 * n * (ξ / 3) := not_le.1 g₃
  refine hbad ?_
  obtain ⟨cs, x, q, hrun, hx, hq⟩ :=
    blocks_runs (X := X) hω.1 hω.2 he hh (fun j => U (σ j)) n y
  have s₁ : ∑ j ∈ Finset.range n, Y₁ (σ j) (P ω j) = ((x:ℝ) - y) / A ^ 2 := by
    rw [hx, Finset.sum_div]
  have s₂ : ∑ j ∈ Finset.range n, Y₂ (σ j) (P ω j) = -(((x:ℝ) - y) / A ^ 2) := by
    rw [← s₁, ← Finset.sum_neg_distrib]
  have s₃ : ∑ j ∈ Finset.range n, Y₃ (σ j) (P ω j) = pathCost X (n * (m * r)) q / A := by
    rw [hq, Finset.sum_div]
  rw [s₁] at g₁
  rw [s₂] at g₂
  rw [s₃] at g₃
  have d₁ : l * a true + (1 - l) * a false = m * w := hdisp
  have d₂ : l * -a true + (1 - l) * -a false = -(m * w) := by rw [← d₁]; ring
  have d₃ : l * b true + (1 - l) * b false ≤
    m * (r * phi X.speed (w * A ^ 2 / r) / A) + ξ / 3 * m := hcost
  rw [d₁] at g₁
  rw [d₂] at g₂
  have hA2 : 0 < A ^ 2 := by positivity
  have hnm : (n:ℝ) * ξ ≤ n * ξ * m := le_mul_of_one_le_right (by positivity) hm1
  have hnξ : 0 ≤ (n:ℝ) * ξ := by positivity
  refine ⟨cs, x, q, hrun, ?_, ?_⟩
  · have h1 : |((x:ℝ) - y) / A ^ 2 - n * m * w| ≤ ξ * (n * m) := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : (x:ℝ) - y - n * m * w * A ^ 2 = (((x:ℝ) - y) / A ^ 2 - n * m * w) * A ^ 2 := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hA2]
    exact mul_le_mul_of_nonneg_right h1 hA2.le
  · have h1 := mul_le_mul_of_nonneg_left d₃ hn0
    have h2 : pathCost X (n * (m * r)) q / A ≤
        (n * m * (r * phi X.speed (w * A ^ 2 / r)) + ξ * (n * m) * A) / A := by
      have h3 : (n * m * (r * phi X.speed (w * A ^ 2 / r)) + ξ * (n * m) * A) / A =
          n * (m * (r * phi X.speed (w * A ^ 2 / r) / A)) + ξ * (n * m) := by field_simp
      rw [h3]
      linarith
    exact (div_le_div_iff_of_pos_right hA0).1 h2

end TetrominoDeposition.Mix.Bins
