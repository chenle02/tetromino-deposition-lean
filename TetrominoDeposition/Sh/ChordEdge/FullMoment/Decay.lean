/-
Le Chen. P:sh-chord B5. Iterate the half-length estimate and recover the L⁸⁰ norms. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Contraction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

/-- Separate norm estimates allow the later supremum argument to use
the same tolerance for both signs. -/
def SmallNorm (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
    let M := scale μ P N B v T r
    eLpNorm (X μ N B v r) 80 P ≤ ENNReal.ofReal (ε*M) ∧
    eLpNorm (Y μ N B v r) 80 P ≤ ENNReal.ofReal (ε*M)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma Bound80.small {Z : Ω → ℝ} (h : Bound80 P Z (q*M^80)) (hz : MemLp Z 80 P)
    (hM : 0 ≤ M) (hε : 0 < ε) (hq : q ≤ ε^80) :
    eLpNorm Z 80 P ≤ ENNReal.ofReal (ε*M) := by
  apply size_of_power hz (by positivity)
  rw [mul_pow]
  exact h.mono (mul_le_mul_of_nonneg_right hq (by positivity))

theorem small (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hf : SmallFlat μ P N B v) (hd : 0 < d) (hj : Join μ P N B v d) :
    SmallNorm μ P N B v := by
  have h (k : ℕ) : Budget μ P N B v ((3/4)^k) := by
    induction k with
    | zero => rw [pow_zero]; exact initial hs
    | succ k ih =>
      rw [pow_succ']
      exact contract hμ hc hs hf hd hj (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) ih
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε^80)
    (by norm_num : (3/4:ℝ) < 1)
  filter_upwards [h k,eventually_ge_atTop 1] with r hb hr
  intro T hT
  obtain ⟨hx,hy,hm,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  obtain ⟨hx',hy'⟩ := hb T hT
  exact ⟨hx'.small hx (zero_le_one.trans hm) hε hk.le,
    hy'.small hy (zero_le_one.trans hm) hε hk.le⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma together (hs : Sizes μ P N B v) (hn : SmallNorm μ P N B v)
    (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      MemLp (X μ N B v r) 80 P ∧ MemLp (Y μ N B v r) 80 P ∧
      eLpNorm (X μ N B v r) 80 P + eLpNorm (Y μ N B v r) 80 P ≤
        ENNReal.ofReal (ε * scale μ P N B v T r) := by
  filter_upwards [hn (ε/2) (by positivity),eventually_ge_atTop 1] with r h hr
  intro T hT
  obtain ⟨hx,hy,hm,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  obtain ⟨hu,hl⟩ := h T hT
  refine ⟨hx,hy,(add_le_add hu hl).trans_eq ?_⟩
  have hp := zero_le_one.trans hm
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TetrominoDeposition.Sh.ChordEdge.FullMoment
