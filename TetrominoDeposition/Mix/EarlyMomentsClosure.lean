/-
Le Chen. The moments of the spatial increments at the ages 0 ≤ T ≤ α.
The physical age is at most one, each score is at most four search depths, and the depth reads
the clocks alone. Book, Chapter 19 (E:mix-9).
-/
module

public import TetrominoDeposition.Mix.EarlyMomentsTarget
public import TetrominoDeposition.Cell.ExpectedDepth
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.TiltDepth

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ}

lemma early_window (hT : T ≤ X.α) :
    ((X.slab 0 T).val.2 : ℝ) - (X.slab 0 T).val.1 ≤ 1 := by
  have h : ((X.slab 0 T).val.2 : ℝ) - (X.slab 0 T).val.1 = (X.physical T : ℝ) := by
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  rw [h, Diagram.physical, Real.coe_toNNReal']
  exact max_le ((div_le_one X.pos).2 hT) zero_le_one

/-- The search depth at the site j over the sticky ages (0,T]. -/
def ageDepth (T : ℝ) (j : ℤ) (ω : S) : ℝ := (scoreDepth (X.N ω) j (X.slab 0 T) .output : ℝ)

/-- At physical age at most one the exponential moment of the depth has a bound free of α. -/
lemma early_depth (hT : T ≤ X.α) (j : ℤ) :
    Integrable (fun ω => Real.exp (ageDepth X T j ω)) X.law ∧
      ∫ ω, Real.exp (ageDepth X T j ω) ∂X.law ≤ Real.exp (24 * Real.exp 1) := by
  have h := (full_depth X.clocks.1 j (X.slab 0 T) .output).2.2.2.2 1
  simp only [one_mul] at h
  refine ⟨h.1,h.2.trans (Real.exp_le_exp.2 ?_)⟩
  have := mul_le_mul_of_nonneg_left (early_window X hT) (Real.exp_pos 1).le
  linarith

/-- The drift cancels, and both scores lie between zero and four depths. -/
lemma early_gap (T : ℝ) (i j : ℤ) : ∀ᵐ ω ∂X.law,
    |X.score 0 T 0 i ω - X.score 0 T 0 j ω| ≤ 4 * max (ageDepth X T i ω) (ageDepth X T j ω) := by
  filter_upwards [search_event X.clocks.1] with ω hω
  have low (k : ℤ) := lineScore_nonneg (b := marks (X.B ω)) (z := k) (w := X.slab 0 T)
    (side := .output) (u := 0 / X.d) hω.1 hω.2
  have up (k : ℤ) := score_bound (b := marks (X.B ω)) (z := k) (w := X.slab 0 T)
    (side := .output) (u := 0 / X.d) hω.1 hω.2
  simp only [zero_div, abs_zero, add_zero, mul_one] at low up
  have hd0 : 0 ≤ X.d := Real.sqrt_nonneg _
  have hd1 : X.d ≤ 1 := Real.sqrt_le_one.2 X.α.property.2
  have e : X.score 0 T 0 i ω - X.score 0 T 0 j ω = X.d *
      (lineScore (X.N ω) (marks (X.B ω)) i (X.slab 0 T) .output 0 -
        lineScore (X.N ω) (marks (X.B ω)) j (X.slab 0 T) .output 0) := by
    simp only [Diagram.score, zero_div]
    ring
  rw [e, abs_mul, abs_of_nonneg hd0]
  refine (mul_le_of_le_one_left (abs_nonneg _) hd1).trans ?_
  have h1 : ageDepth X T i ω ≤ max (ageDepth X T i ω) (ageDepth X T j ω) := le_max_left _ _
  have h2 : ageDepth X T j ω ≤ max (ageDepth X T i ω) (ageDepth X T j ω) := le_max_right _ _
  have ui := up i
  have uj := up j
  simp only [ageDepth] at h1 h2 ⊢
  exact abs_sub_le_iff.2 ⟨by linarith [low j],by linarith [low i]⟩

/-- A power of the larger depth against the two exponentials. -/
lemma pow_max_le {x y : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    (4 * max x y) ^ q ≤ 4 ^ q * q.factorial * (Real.exp x + Real.exp y) := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have h1 : max x y ^ q ≤ q.factorial * Real.exp (max x y) := by
    have := Real.pow_div_factorial_le_exp (max x y) hm q
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : Real.exp (max x y) ≤ Real.exp x + Real.exp y := by
    rcases max_choice x y with h | h <;> rw [h]
    · linarith [Real.exp_pos y]
    · linarith [Real.exp_pos x]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)

lemma score_ae (T : ℝ) (i : ℤ) : AEMeasurable (X.score 0 T 0 i) X.law :=
  ((lineScore_ae (cell_inputs X.clocks) i (X.slab 0 T) .output (0 / X.d)).const_mul X.d).sub_const _

/-- **The moments at the ages 0 ≤ T ≤ α**, with L q = 2 · 4^q · q! · exp(24 e). -/
theorem uniformEarlyMoments : UniformEarlyMoments.{v} := by
  refine ⟨fun q => 4 ^ q * q.factorial * (2 * Real.exp (24 * Real.exp 1)),?_⟩
  intro S _ X T _ hT q i m _ hm
  obtain ⟨i1,b1⟩ := early_depth X hT i
  obtain ⟨i2,b2⟩ := early_depth X hT (i + m)
  have dom := (i1.add i2).const_mul ((4:ℝ) ^ q * q.factorial)
  have bound : ∀ᵐ ω ∂X.law, |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q ≤
      4 ^ q * q.factorial * (Real.exp (ageDepth X T i ω) + Real.exp (ageDepth X T (i + m) ω)) := by
    filter_upwards [early_gap X T i (i + m)] with ω h
    exact (pow_le_pow_left₀ (abs_nonneg _) h q).trans
      (pow_max_le (Nat.cast_nonneg _) q)
  have int : Integrable (fun ω => |X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω| ^ q) X.law := by
    refine dom.mono' ((continuous_abs.measurable.comp_aemeasurable
      ((score_ae X T i).sub (score_ae X T (i + m)))).pow_const q).aestronglyMeasurable ?_
    filter_upwards [bound] with ω h
    rw [Real.norm_of_nonneg (by positivity)]
    exact h
  refine ⟨int,(integral_mono_ae int dom bound).trans ?_⟩
  have one : (1:ℝ) ≤ (m:ℝ) ^ ((q:ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) one)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end TetrominoDeposition.Mix
