/- Le Chen. T:width-limit. Two observations on the centered catalogue. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Uniform
public import TetrominoDeposition.FiniteRing.WidthLimit.Conclude
public import TetrominoDeposition.FiniteRing.WidthLimit.Changing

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
  {L : ℕ → ℕ} [∀ i, NeZero (L i)] {t : Time}

omit [IsProbabilityMeasure μ] in
lemma line_center (h : Inputs μ P N B) (t : Time) :
    lineVariance P N B t = moment P N B t 2 - (moment P N B t 1)^2 := by
  simp only [lineVariance, variance_eq_sub ((height_moments h t 0).power 2 (by simp)),
    moment, site, pow_one, Pi.pow_apply]

lemma poisson (h : Inputs μ P N B) (hL : Tendsto L atTop atTop)
    (ha : ∀ i, Admissible (L i) μ) (t : Time) :
    WidthL1 (fun _ => P) (fun i ω => widthSq (board (L i) (N ω) (B ω) t))
      (lineVariance P N B t) := by
  rw [line_center h t]
  exact conclude (L := L) (fun _ => P) (fun i ω => board (L i) (N ω) (B ω) t)
    (moment P N B t) (fun q i => avg_mem h (ha i) t q)
    (spatial h hL ha (s := fun _ => t) tendsto_const_nhds)

def exactBoard (M : ℕ) [NeZero M] (n : Counts) (b : Marks) (j : ℕ) : Surface M :=
  height (centeredStream M n b) j

/-- The Poisson observation at density j/L uses the same ordered stream as the
finite prefix. The count is independent of the entire stream. -/
lemma compare_one (h : Inputs μ P N B) {M : ℕ} [NeZero M] (ha : Admissible M μ)
    (j q : ℕ) (c : ℝ) :
    mse P (fun ω => avg q (exactBoard M (N ω) (B ω) j)) c ≤
    2 * mse P (fun ω => avg q (board M (N ω) (B ω) (j / (M : Time)))) c := by
  obtain ⟨_,hk,hz,hi⟩ := centeredLaw h M (j / (M : Time))
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))] at hk
  exact changing ha hz j q c hk hi (avg_mem h ha _ q)

lemma deterministic (h : Inputs μ P N B) (hL : Tendsto L atTop atTop)
    (ha : ∀ i, Admissible (L i) μ) (j : ℕ → ℕ)
    (hj : Tendsto (fun i => (j i : ℝ) / (L i : ℝ)) atTop (𝓝 (t : ℝ))) :
    WidthL1 (fun _ => P) (fun i ω => widthSq (exactBoard (L i) (N ω) (B ω) (j i)))
      (lineVariance P N B t) := by
  let s := fun i => (j i : Time) / L i
  have hs : Tendsto s atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    simpa only [s, NNReal.coe_div, NNReal.coe_natCast] using hj
  rw [line_center h t]
  refine conclude (L := L) (fun _ => P)
    (fun i ω => exactBoard (L i) (N ω) (B ω) (j i)) (moment P N B t) ?_ ?_
  · intro q i
    exact fixed_mem (ha i) (centeredLaw h (L i) t).2.2.1 (j i) q
  · intro q
    refine squeeze_zero (fun _ => mse_nonneg _ _ _) (fun i => compare_one h (ha i) (j i) q _) ?_
    simpa only [mul_zero] using (spatial h hL ha hs q).const_mul 2

omit [IsProbabilityMeasure P] in
lemma of_law {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)] {Q : ∀ i, Measure (S i)}
    {H : ∀ i, S i → Surface (L i)} {G : ∀ i, Ω → Surface (L i)} {c : ℝ}
    (hl : ∀ i, IdentDistrib (H i) (G i) (Q i) P)
    (hw : WidthL1 (fun _ => P) (fun i ω => widthSq (G i ω)) c) :
    WidthL1 Q (fun i ω => widthSq (H i ω)) c := by
  have e (i : ℕ) : IdentDistrib (fun ω => widthSq (H i ω)) (fun ω => widthSq (G i ω))
      (Q i) P := (hl i).comp (show Measurable (widthSq (L := L i)) by
        unfold widthSq mean; fun_prop)
  refine ⟨fun i => (e i).integrable_iff.mpr (hw.1 i), hw.2.congr (fun i => ?_)⟩
  exact ((e i).comp (show Measurable (fun x : ℝ => |x - c|) by fun_prop)).integral_eq.symm

end TetrominoDeposition.FiniteRing.Limit
