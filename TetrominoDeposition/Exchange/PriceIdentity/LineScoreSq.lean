/-
Le Chen. Square integrability of lineScore and of offered-minus-lineScore at any
window (including duration < 1), from the exponential depth domination of
DepthLaw and elementary finite-sup bounds.
-/
module

public import TetrominoDeposition.Cell.ExpectedDepth
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.GaussianTarget
public import TetrominoDeposition.Gaussian.FlatMixed.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma sq_le_exp_two_mul {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp (2 * x) := by
  have h1 : 0 ≤ 1 + x := by linarith
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : (1 + x) ^ 2 ≤ (Real.exp x) ^ 2 := by nlinarith
  have he : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h3
  nlinarith

lemma scoreDepth_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (h : Clocks P N) (z : ℤ) (w : Window) (side : EndFixed) :
    Integrable (fun ω => ((scoreDepth (N ω) z w side : ℕ) : ℝ) ^ 2) P := by
  let D : Ω → ℝ := fun ω => ((scoreDepth (N ω) z w side : ℕ) : ℝ)
  have hD := (full_depth (N := N) h z w side).2.2
  have hDint : Integrable D P := hD.1
  have hexp : Integrable (fun ω => Real.exp (2 * D ω)) P := (hD.2.2 2).1
  have hsqae : AEStronglyMeasurable (fun ω => (D ω) ^ 2) P :=
    (hDint.aestronglyMeasurable.pow 2).congr (Filter.Eventually.of_forall fun ω => by simp)
  apply hexp.mono' hsqae
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_exp_two_mul (Nat.cast_nonneg _)

lemma lineScore_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
    (hIn : Inputs μ P N B) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) :
    Integrable (fun ω => (lineScore (N ω) (B ω) z w side u) ^ 2) P := by
  have hC : Clocks P N := hIn.1
  have hD2 : Integrable (fun ω => ((scoreDepth (N ω) z w side : ℕ) : ℝ) ^ 2) P :=
    scoreDepth_sq_integrable hC z w side
  have hM : Integrable (fun ω => (4 * (1 + |u|)) ^ 2 * ((scoreDepth (N ω) z w side : ℕ) : ℝ) ^ 2) P :=
    hD2.const_mul _
  have hLae : AEStronglyMeasurable (fun ω => (lineScore (N ω) (B ω) z w side u) ^ 2) P := by
    have hm := (lineScore_ae hIn z w side u).aestronglyMeasurable
    exact (hm.pow 2).congr (Filter.Eventually.of_forall fun ω => by simp)
  apply hM.mono' hLae
  filter_upwards [search_event hC] with ω hw
  have hL0 : (0:ℝ) ≤ lineScore (N ω) (B ω) z w side u := lineScore_nonneg hw.1 hw.2
  have hL1 := score_bound (b := B ω) (z := z) (w := w) (side := side) (u := u) hw.1 hw.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

lemma offered_diff_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℤ} (hA : A.Nonempty) {f : ℤ → ℝ} {prof : Ω → Profile ℝ} {c : ℤ}
    (hprof : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    (hg : ∀ i : ℤ, Integrable (fun ω => (prof ω i - prof ω c + f i) ^ 2) P) :
    Integrable (fun ω => (Gaussian.offered A hA f (prof ω) - prof ω c) ^ 2) P := by
  have hsum : Integrable (fun ω => ∑ i ∈ A, (prof ω i - prof ω c + f i) ^ 2) P :=
    integrable_finsetSum A (fun i _ => hg i)
  have hoffae : AEMeasurable (fun ω => Gaussian.offered A hA f (prof ω)) P :=
    (Gaussian.FlatProof.offered_measurable hA f).comp_aemeasurable (AEMeasurable.of_eval hprof)
  have hSae : AEStronglyMeasurable (fun ω => (Gaussian.offered A hA f (prof ω) - prof ω c) ^ 2) P := by
    have h1 : AEStronglyMeasurable (fun ω => Gaussian.offered A hA f (prof ω) - prof ω c) P :=
      (hoffae.aestronglyMeasurable.sub (hprof c).aestronglyMeasurable)
    exact (h1.pow 2).congr (Filter.Eventually.of_forall fun ω => by simp)
  apply hsum.mono' hSae
  apply Filter.Eventually.of_forall
  intro ω
  have hmax : A.sup' hA (fun i => prof ω i + f i - prof ω c) =
      Gaussian.offered A hA f (prof ω) - prof ω c := by
    have hoff : Gaussian.offered A hA f (prof ω) = A.sup' hA (fun i => prof ω i + f i) := rfl
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      have hle : prof ω i + f i ≤ A.sup' hA (fun i => prof ω i + f i) :=
        Finset.le_sup' (fun i => prof ω i + f i) hi
      rw [hoff]
      linarith
    · apply sub_le_iff_le_add.mpr
      rw [hoff]
      apply Finset.sup'_le
      intro i hi
      have hle : prof ω i + f i - prof ω c ≤ A.sup' hA (fun i => prof ω i + f i - prof ω c) :=
        Finset.le_sup' (fun i => prof ω i + f i - prof ω c) hi
      linarith
  obtain ⟨i0, hi0, hio⟩ := Finset.exists_mem_eq_sup' (s := A) (H := hA)
    (fun i => prof ω i + f i - prof ω c)
  have heval : Gaussian.offered A hA f (prof ω) - prof ω c = prof ω i0 - prof ω c + f i0 := by
    rw [← hmax, hio]
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _), heval]
  exact Finset.single_le_sum (s := A) (f := fun i => (prof ω i - prof ω c + f i) ^ 2)
    (fun i _ => sq_nonneg (prof ω i - prof ω c + f i)) hi0

end TetrominoDeposition.Exchange.PriceIdentity
