/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Balance
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Moves
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Far

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- The deterministic iteration cannot charge the old-age profile
at every age. Average at one fixed pair after all scales are chosen. -/
lemma impossible (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {v C D ε τ A r T : ℝ}
    {χ : Counts × Marks → ℤ × ℤ} (hs : Sizes μ P N B v) (hr : 2 ≤ r) (hT : r ≤ T)
    (hC : 0 < C) (hD : 1 ≤ D) (hA : 1 ≤ A) (hbig : 8*C*(2+2*D)+40 < A)
    (hl : 32/A^2 ≤ ε^2/8) (ht : (5+32*A^2)*τ^2 ≤ ε^2/8)
    (n : ℕ) (hn₁ : 4*A^2 ≤ n*(ε^2/8)) (hn₂ : n*(ε^2/8) ≤ 8*A^2) (hn : n*τ ≤ 1)
    (hw : NearAt μ P N B v (scale μ P N B v T r) r τ χ)
    (hact : Active μ P N B χ D r (scale μ P N B v T r) ε τ)
    (havg : ∀ᶠ H : ℝ in atTop, ∀ i j : ℤ,
      let f := fun u => ∫ ω, separation μ N B (n*r) i j u ω ∂P
      IntegrableOn f (Icc 0 H) volume ∧
        (∫ u in Icc 0 H, f u) / H ≤ C * scale μ P N B v T r * (1 + |(i:ℝ)-j| / r)) :
    False := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hA₀ := zero_lt_one.trans_le hA
  have hn₀ : 0 < (n : ℝ) := by
    by_contra! hh
    linarith only [hn₁,mul_nonpos_of_nonpos_of_nonneg hh (by positivity : 0 ≤ ε^2/8),
      sq_pos_of_pos hA₀]
  let M := scale μ P N B v T r
  have hM : 0 < M := zero_lt_one.trans_le ((hs T (hr₁.trans hT)).2 r ⟨hr₁,hT⟩).2.2.1
  obtain ⟨j,hj,hj'⟩ := centre hD hr A
  obtain ⟨H,hH,hf,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (havg.and (age_drift hμ hc hs 0 (n*r) M le_rfl (mul_pos hn₀ hr₀) hM))).exists
  simp only [add_zero] at hg
  have hj₀ : 1 + |(j:ℝ) - ((0:ℤ):ℝ)| / r ≤ 2+2*D := by simpa using hj
  have h := averaged hH hA₀ hM hC hn hj₀ (hf j 0).1 hg.1 (hf j 0).2 hg.2
    (fun s h => charge hμ hc hD hr₀ hM hw hA₀ hl ht hact n hn₁ hn₂ j hj' s h.1)
  linarith only [h,hbig,hA]

/-- The constants from the separated pair bound and the age estimate
are fixed before applying the near-winner theorem at tolerance τ. -/
theorem small (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {v : ℝ}
    (hs : Sizes μ P N B v) (hsp : AgeSpread μ P N B v)
    {χ : ℝ → ℝ → Counts × Marks → ℤ × ℤ}
    (hw : ∀ τ : ℝ, 0 < τ → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      NearAt μ P N B v (scale μ P N B v T r) r τ (χ r T)) :
    SmallFlat μ P N B v := by
  obtain ⟨C,hC,havg⟩ := hsp
  obtain ⟨D,hD,hsep⟩ := far hμ hc hs (by
    intro e he
    filter_upwards [hw e he] with r h T hT
    exact bias hc (h T hT))
  intro e he
  let ε := min e 1
  have hε : 0 < ε := lt_min he zero_lt_one
  obtain ⟨A,hA,hbig,hl,n,hn₁,hn₂,τ,hτ,ht,hn⟩ := parameters hε (min_le_right _ _) C D
  filter_upwards [havg,hsep τ hτ, hw τ hτ,eventually_ge_atTop (2:ℝ)] with r h₁ h₂ h₃ hr
  intro T hT y
  let M := scale μ P N B v T r
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hM : 0 < M := zero_lt_one.trans_le ((hs T (hr₁.trans hT)).2 r ⟨hr₁,hT⟩).2.2.1
  have hq := flat_fourth hc hs hr₁ hT
  have hi := ((hq y).1.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_sq
  refine ⟨hi,?_⟩
  have eq : (∫ ω, (chordScore μ N B r 0 y ω - r*v)^2 ∂P) =
      (∫ ω, (chordScore μ N B r 0 0 ω - r*v)^2 ∂P) :=
    ((Cell.same_score hc .output 0 (chordTime μ r) y).comp
      (show Measurable fun x : ℝ => (x-r*v)^2 from
        (measurable_id.sub_const _).pow_const _)).integral_eq
  refine eq.le.trans (le_trans ?_ (pow_le_pow_left₀ (mul_pos hε hM).le
    (mul_le_mul_of_nonneg_right (show ε ≤ e from min_le_left _ _) hM.le) 2))
  by_contra! hbad
  have hact : Active μ P N B (χ r T) D r M ε τ := fun i j hij =>
    increments hc hr₀ hM (h₃ T hT) i j hq (hbad.le.trans (h₂ T hT i j hij))
  refine impossible hμ hc hs hr hT hC hD hA hbig hl ht n hn₁ hn₂ hn (h₃ T hT) hact ?_
  filter_upwards [h₁ T hT (n*r) (by positivity)] with H h i j
  exact (h i j).2

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
