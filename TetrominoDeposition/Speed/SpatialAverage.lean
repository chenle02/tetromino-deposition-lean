/-
Le Chen. The spatial average A of a slope limit (book: the random slope). The pinned shift
`shiftMap = repin ∘ shift 1` preserves ν (I2), and the Birkhoff sums of grad P 0 telescope to
P n − P 0. So (P n − P 0)/n converges in L¹(ν) to an invariant A with E A = E grad P 0
(`l1_meanErgodic`). On the other side the shift by −n carries (P 0 − P(−n))/n − A to (Q n − Q
0)/n − A(Q), so the backward averages converge to the same A. Book, Chapter 14 (I5).
-/
module

public import TetrominoDeposition.Speed.MeanErgodicInvariant
public import TetrominoDeposition.Speed.FirstMoment
public import TetrominoDeposition.Speed.ShiftLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Ages

universe v

/-- The pinned unit shift of a profile. -/
def shiftMap (P : Profile ℝ) : Profile ℝ := repin (shift 1 P)

lemma shiftMap_measurable : Measurable shiftMap := (repinShift_continuous 1).measurable

lemma grad_shiftMap (P : Profile ℝ) (j : ℤ) : grad (shiftMap P) j = grad P (j + 1) := by
  simp only [grad, shiftMap, repin, shift]
  ring_nf

lemma grad_iterate (k : ℕ) (P : Profile ℝ) (j : ℤ) :
    grad (shiftMap^[k] P) j = grad P (j + k) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, grad_shiftMap]
    congr 1
    push_cast
    ring

lemma repin_shift_repin (i : ℤ) (Q : Profile ℝ) : repin (shift i (repin Q)) = repin (shift i Q) := by
  funext j
  simp only [repin, shift]
  ring

lemma iterate_repin (k : ℕ) (Q : Profile ℝ) : shiftMap^[k] (repin Q) = repin (shift k Q) := by
  induction k generalizing Q with
  | zero =>
    funext j
    simp [repin, shift]
  | succ k ih =>
    rw [Function.iterate_succ_apply, shiftMap, repin_shift_repin, ih]
    funext j
    simp only [repin, shift]
    push_cast
    ring_nf

lemma birkhoffSum_grad (n : ℕ) (P : Profile ℝ) :
    birkhoffSum shiftMap (fun P => grad P 0) n P = P n - P 0 := by
  induction n with
  | zero => simp [birkhoffSum_zero_apply]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, grad_iterate, zero_add]
    simp only [grad]
    push_cast
    ring

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma shiftBy_preserving (hl : SlopeLimit X u ν) (i : ℤ) :
    MeasurePreserving (fun P => repin (shift i P)) ν ν :=
  ⟨(repinShift_continuous i).measurable, (slope_shift X hl i).map_eq⟩

lemma shiftMap_preserving (hl : SlopeLimit X u ν) : MeasurePreserving shiftMap ν ν :=
  shiftBy_preserving hl 1

lemma integral_comp_preserving {ψ : Profile ℝ → Profile ℝ} (hψ : MeasurePreserving ψ ν ν)
    {F : Profile ℝ → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ P, F (ψ P) ∂ν = ∫ P, F P ∂ν := by
  have e := integral_map hψ.measurable.aemeasurable (by rw [hψ.map_eq]; exact hF) (f := F)
  rw [hψ.map_eq] at e
  exact e.symm

lemma iterate_invariant {σ : Profile ℝ → Profile ℝ} (hσ : MeasurePreserving σ ν ν)
    {A : Profile ℝ → ℝ} (hinv : (A ∘ σ) =ᵐ[ν] A) (k : ℕ) : (A ∘ σ^[k]) =ᵐ[ν] A := by
  induction k with
  | zero => exact Eventually.of_forall fun P => rfl
  | succ k ih =>
    rw [Function.iterate_succ]
    exact (hσ.quasiMeasurePreserving.ae_eq_comp ih).trans hinv

/-- The spatial average of a slope limit, from both sides. -/
theorem spatial_average (hl : SlopeLimit X u ν) :
    ∃ A : Profile ℝ → ℝ, Integrable A ν ∧ ∫ P, A P ∂ν = ∫ P, grad P 0 ∂ν ∧
      (A ∘ shiftMap) =ᵐ[ν] A ∧
      Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P 0 - P (-(n:ℤ))) - A P| ∂ν) atTop (𝓝 0) := by
  haveI := hl.1
  have hσ := shiftMap_preserving hl
  have hg := (slope_grad hl 0).1
  obtain ⟨A, hA, hmean, hT⟩ := l1_meanErgodic hσ hg
  have hinv := l1_limit_invariant hσ hg hA hT
  have hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0) := by
    refine hT.congr fun n => ?_
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [birkhoffAverage, birkhoffSum_grad, smul_eq_mul]
  refine ⟨A, hA, hmean, hinv, hfwd, hfwd.congr fun n => ?_⟩
  -- the shift by -n carries the forward integrand to the backward one
  set ψ : Profile ℝ → Profile ℝ := fun P => repin (shift (-(n:ℤ)) P) with hψ_def
  have hψ := shiftBy_preserving hl (-(n:ℤ))
  have hiter := iterate_invariant hσ hinv n
  have hAψ : ∀ᵐ P ∂ν, A (ψ P) = A P := by
    filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp hiter, hl.2.1] with P h hP0
    have e : shiftMap^[n] (ψ P) = P := by
      rw [hψ_def, iterate_repin]
      funext j
      simp only [repin, shift]
      ring_nf
      rw [hP0, sub_zero]
    have h' : A (shiftMap^[n] (ψ P)) = A (ψ P) := h
    rw [e] at h'
    exact h'.symm
  have hm : Measurable (fun Q : Profile ℝ => (n:ℝ)⁻¹ * (Q n - Q 0)) := by fun_prop
  have hF : AEStronglyMeasurable (fun Q : Profile ℝ => |(n:ℝ)⁻¹ * (Q n - Q 0) - A Q|) ν :=
    continuous_abs.comp_aestronglyMeasurable (hm.aestronglyMeasurable.sub hA.aestronglyMeasurable)
  rw [← integral_comp_preserving hψ hF]
  refine integral_congr_ae ?_
  filter_upwards [hAψ] with P hP
  rw [hP]
  simp only [hψ_def, repin, shift]
  ring_nf

end TetrominoDeposition.Speed
