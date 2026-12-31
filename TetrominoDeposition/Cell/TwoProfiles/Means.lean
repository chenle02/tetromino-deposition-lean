/-
Le Chen. Measurability on clocks times profiles, and the mean of the stationary profile at a
start chosen from the clocks. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Ends
public import TetrominoDeposition.Cell.RealReader
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Endgame.LocalPaths
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {σ : Measure (Profile ℝ)} {A : Set Ω} {x : Ω → ℤ}

lemma height_meas (t : Time) (i : ℤ) :
    Measurable (fun q : (Counts × Bits) × Profile ℝ => height q.1.1 q.1.2 t i q.2) := by
  obtain ⟨f, hf, he⟩ := real_flow_causal 0 t i
  simp only [height, he]
  exact hf.comp (((measurable_stopped t).comp
    (measurable_fst.fst.prodMk (marks_meas.comp measurable_fst.snd))).prodMk measurable_snd)

lemma prod_height_meas {N : Ω → Counts} {M : Ω → Bits} (hN : Measurable N)
    (hM : Measurable M) (t : Time) (i : ℤ) :
    Measurable (fun p : Ω × Profile ℝ => height (N p.1) (M p.1) t i p.2) :=
  (height_meas t i).comp
    (((hN.comp measurable_fst).prodMk (hM.comp measurable_fst)).prodMk measurable_snd)

lemma start_meas (hx : Measurable x) :
    Measurable (fun p : Ω × Profile ℝ => p.2 (x p.1)) := by
  have h : Measurable (fun q : Profile ℝ × ℤ => q.1 q.2) :=
    measurable_from_prod_countable_left (fun k => measurable_pi_apply k)
  exact h.comp (measurable_snd.prodMk (hx.comp measurable_fst))

omit [MeasurableSpace Ω] in
/-- On a bounded range, the profile at a start chosen from the clocks is a
finite sum of products of a clock event and one coordinate. -/
lemma start_sum {R : ℕ} (hR : ∀ ω, |x ω| ≤ R) (p : Ω × Profile ℝ) :
    A.indicator (fun _ => (1:ℝ)) p.1 * p.2 (x p.1) =
      ∑ k ∈ Finset.Icc (-(R:ℤ)) R, (A ∩ x ⁻¹' {k}).indicator (fun _ => (1:ℝ)) p.1 * p.2 k := by
  have hk : x p.1 ∈ Finset.Icc (-(R:ℤ)) R := by
    have := hR p.1
    rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.mp this]
  rw [Finset.sum_eq_single (x p.1)]
  · by_cases ha : p.1 ∈ A
    · simp [ha]
    · simp [ha]
  · intro k _ hne
    have : p.1 ∉ A ∩ x ⁻¹' {k} := fun h => hne h.2.symm
    simp [this]
  · intro h; exact absurd hk h

/-- E[1_A X(x)] = 0 when A and x depend on the clocks only. -/
lemma start_mean_zero [IsProbabilityMeasure P] [IsProbabilityMeasure σ]
    (hA : MeasurableSet A) (hx : Measurable x) {R : ℕ} (hR : ∀ ω, |x ω| ≤ R)
    (h0 : ∀ i, Integrable (fun X : Profile ℝ => X i) σ ∧ (∫ X, X i ∂σ) = 0) :
    Integrable (fun p : Ω × Profile ℝ => A.indicator (fun _ => (1:ℝ)) p.1 * p.2 (x p.1))
        (P.prod σ) ∧
      (∫ p, A.indicator (fun _ => (1:ℝ)) p.1 * p.2 (x p.1) ∂P.prod σ) = 0 := by
  have hS : ∀ k : ℤ, MeasurableSet (A ∩ x ⁻¹' {k}) :=
    fun k => hA.inter (hx (measurableSet_singleton k))
  have hi : ∀ k : ℤ, Integrable
      (fun p : Ω × Profile ℝ => (A ∩ x ⁻¹' {k}).indicator (fun _ => (1:ℝ)) p.1 * p.2 k)
      (P.prod σ) :=
    fun k => ((integrable_const (1:ℝ)).indicator (hS k)).mul_prod (h0 k).1
  have he := funext (start_sum (A := A) hR)
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_prod_mul (μ := P) (ν := σ) ((A ∩ x ⁻¹' {k}).indicator (fun _ => (1:ℝ)))
    (fun X : Profile ℝ => X k), (h0 k).2, mul_zero]

end TetrominoDeposition.Cell.TwoProfiles
