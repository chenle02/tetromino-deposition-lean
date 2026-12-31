/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The laws of the pinned profile at one age,
and their means over a grid of ages. They are stationary in space and have bounded gradient
moments, so the means have a limit in law with the same two properties. The grid replaces the
book's integral over the age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Compact
public import TetrominoDeposition.Sh.Equilibrium.Moment
public import TetrominoDeposition.Speed.DynamicsLaw
public import TetrominoDeposition.Speed.SpatialAverage

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

section Mean

variable {X : Type*} [MeasurableSpace X]

/-- The mean of the first K+1 laws of a sequence. -/
def meanLaw (μ : ℕ → ProbabilityMeasure X) (K : ℕ) : ProbabilityMeasure X :=
  ⟨((K + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (K + 1), (μ k : Measure X), ⟨by
    rw [smul_apply, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩⟩

lemma mean_lintegral (μ : ℕ → ProbabilityMeasure X) (K : ℕ) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(meanLaw μ K : Measure X) =
      ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫⁻ x, f x ∂(μ k : Measure X) := by
  change ∫⁻ x, f x ∂(((K + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (K + 1), (μ k : Measure X)) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]

lemma mean_apply (μ : ℕ → ProbabilityMeasure X) (K : ℕ) (s : Set X) :
    (meanLaw μ K : Measure X) s =
      ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (K + 1), (μ k : Measure X) s := by
  change (((K + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (K + 1), (μ k : Measure X)) s = _
  rw [smul_apply, sum_apply, smul_eq_mul]

/-- A map that keeps each law keeps their mean. -/
lemma mean_map {μ : ℕ → ProbabilityMeasure X} {T : X → X} (hT : Measurable T)
    (h : ∀ k, (μ k : Measure X).map T = μ k) (K : ℕ) :
    (meanLaw μ K : Measure X).map T = meanLaw μ K := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, mean_apply, mean_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Measure.map_apply hT hs, h k]

end Mean

lemma mean_moderate {B : ℝ≥0} {μ : ℕ → ProbabilityMeasure (Profile ℝ)}
    (h : ∀ k, μ k ∈ Moderate B) (K : ℕ) : meanLaw μ K ∈ Moderate B := by
  constructor
  · rw [ae_iff, mean_apply, Finset.sum_eq_zero fun k _ => ae_iff.1 (h k).1, mul_zero]
  · intro j
    rw [mean_lintegral]
    calc _ ≤ ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range (K + 1), (B : ℝ≥0∞) := by
          gcongr with k _
          exact (h k).2 j
      _ = B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- Move the origin by d and pin again. -/
def move (d : ℤ) (p : Profile ℝ) : Profile ℝ := repin (shift d p)

lemma move_continuous (d : ℤ) : Continuous (move d) :=
  repin_continuous.comp (continuous_pi fun x => continuous_apply (x + d))

/-- A continuous map that keeps each law of a sequence keeps its limit in law. -/
lemma limit_map {μ : ℕ → ProbabilityMeasure (Profile ℝ)} {ν : ProbabilityMeasure (Profile ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) {T : Profile ℝ → Profile ℝ} (hT : Continuous T)
    (hμ : ∀ n, (μ n : Measure (Profile ℝ)).map T = μ n) :
    (ν : Measure (Profile ℝ)).map T = ν := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h hT
  have h2 : (fun n => (μ n).map T) = μ :=
    funext fun n => Subtype.ext (hμ n)
  rw [h2] at h1
  exact congrArg (fun κ : ProbabilityMeasure (Profile ℝ) => (κ : Measure (Profile ℝ)))
    (tendsto_nhds_unique h1 h)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The profile at age t from the line of slope e, pinned at zero. -/
def agePin (e : ℝ) (t : Time) (n : Counts) : Profile ℝ := repin (flowOf n (line e) t)

lemma agePin_measurable (hp : PathMaxima) (e : ℝ) (t : Time) : Measurable (agePin e t) :=
  repin_continuous.measurable.comp (Measurable.of_eval fun y =>
    (flowAt_measurable hp t y).comp (measurable_const.prodMk measurable_id))

lemma agePin_shift (hp : PathMaxima) {n : Counts} (hn : good n) (e : ℝ) (t : Time) (d : ℤ) :
    agePin e t (shift d n) = move d (agePin e t n) := by
  have h1 : shift d (fun x => line e x + -(e * d)) = line e := by
    funext x; simp only [shift, line]; push_cast; ring
  have k := translate_flow reads_one hn (marks full) d 0 (fun x => line e x + -(e * d)) t
  rw [h1] at k
  change flowOf (shift d n) (line e) t = shift d (flowOf n (fun x => line e x + -(e * d)) t) at k
  rw [flow_add_const hp hn] at k
  funext i
  simp only [agePin, move, repin, k, shift]
  ring

/-- The law of the pinned profile at age t. -/
def ageLaw (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) (t : Time) :
    ProbabilityMeasure (Profile ℝ) :=
  ⟨P.map (fun ω => agePin e t (N ω)), (Measure.isProbabilityMeasure_map_iff
    ((agePin_measurable hp e t).comp hc.1).aemeasurable).mpr inferInstance⟩

lemma ageLaw_move (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) (t : Time) (d : ℤ) :
    (ageLaw hp hc e t : Measure (Profile ℝ)).map (move d) = ageLaw hp hc e t := by
  have hm := agePin_measurable hp e t
  have k := (((catalogue_input_shift (full_inputs hc) d).comp measurable_fst).comp hm).map_eq
  have hN : Measurable fun ω => agePin e t (N ω) := hm.comp hc.1
  change (P.map fun ω => agePin e t (N ω)).map (move d) = P.map fun ω => agePin e t (N ω)
  rw [Measure.map_map (move_continuous d).measurable hN]
  refine (Measure.map_congr ?_).trans k
  filter_upwards [search_event hc] with ω hω
  exact (agePin_shift hp hω.1 e t d).symm

/-- The common bound on the gradient moments at slope e. -/
def level (P : Measure Ω) (N : Ω → Counts) (e : ℝ) : ℝ≥0 :=
  (4 * anchorSpeed P N e + 3 * |e|).toNNReal

lemma ageLaw_moderate (hp : PathMaxima) (hb : AnchorBondMoment.{u}) (hc : Clocks P N) (e : ℝ)
    (t : Time) : ageLaw hp hc e t ∈ Moderate (level P N e) := by
  have hm : Measurable fun ω => agePin e t (N ω) := (agePin_measurable hp e t).comp hc.1
  constructor
  · change ∀ᵐ p ∂P.map (fun ω => agePin e t (N ω)), p 0 = 0
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact Eventually.of_forall fun ω => by simp [agePin, repin]
  · intro j
    obtain ⟨hi, hle⟩ := hb Ω P N hc t e
    have h0 : ∫⁻ p, ‖grad p 0‖ₑ ∂(ageLaw hp hc e t : Measure (Profile ℝ)) ≤ level P N e := by
      change ∫⁻ p, ‖grad p 0‖ₑ ∂P.map (fun ω => agePin e t (N ω)) ≤ _
      rw [lintegral_map (grad_continuous 0).measurable.eNorm hm]
      have e1 (ω : Ω) : grad (agePin e t (N ω)) 0 = anchorBond N t e 0 ω := by
        simp only [agePin, repin, grad]
        change _ = flowOf (N ω) (line e) t (0 + 1) - flowOf (N ω) (line e) t 0
        ring
      simp only [e1]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
      refine ENNReal.ofReal_le_ofReal ?_
      have i1 : Integrable (fun ω => |anchorBond N t e 0 ω - e|) P :=
        (hi.sub (integrable_const e)).abs
      have k : ∫ ω, ‖anchorBond N t e 0 ω‖ ∂P ≤ ∫ ω, (|anchorBond N t e 0 ω - e| + |e|) ∂P := by
        refine integral_mono hi.norm (i1.add (integrable_const _)) fun ω => ?_
        have := abs_add_le (anchorBond N t e 0 ω - e) e
        rwa [sub_add_cancel] at this
      rw [integral_add i1 (integrable_const _)] at k
      simp only [integral_const, probReal_univ, one_smul] at k
      linarith
    calc ∫⁻ p, ‖grad p j‖ₑ ∂(ageLaw hp hc e t : Measure (Profile ℝ))
        = ∫⁻ p, ‖grad (move j p) 0‖ₑ ∂(ageLaw hp hc e t : Measure (Profile ℝ)) := by
          refine lintegral_congr fun p => ?_
          simp only [move, repin, shift, grad]
          congr 1
          rw [show (0 : ℤ) + 1 + j = j + 1 by ring, zero_add]
          ring
      _ = ∫⁻ p, ‖grad p 0‖ₑ ∂(ageLaw hp hc e t : Measure (Profile ℝ)).map (move j) :=
          (lintegral_map (grad_continuous 0).measurable.eNorm (move_continuous j).measurable).symm
      _ ≤ level P N e := by rw [ageLaw_move]; exact h0

/-- The mean over the ages k/2^m, k ≤ 4^m. The mesh tends to zero and the horizon to infinity. -/
def gridLaw (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) (m : ℕ) : ProbabilityMeasure (Profile ℝ) :=
  meanLaw (fun k => ageLaw hp hc e (k / 2 ^ m)) (4 ^ m)

/-- The means over the grids have a limit in law along a subsequence. It is pinned, stationary in
space, and keeps the bound on the gradients. -/
theorem grid_limit (hp : PathMaxima) (hb : AnchorBondMoment.{u}) (hc : Clocks P N) (e : ℝ) :
    ∃ ν ∈ Moderate (level P N e), (∀ d, (ν : Measure (Profile ℝ)).map (move d) = ν) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨ν, hν, φ, hφ, h⟩ := moderate_subseq (μ := gridLaw hp hc e) fun m =>
    mean_moderate (fun k => ageLaw_moderate hp hb hc e _) _
  exact ⟨ν, hν, fun d => limit_map h (move_continuous d) fun n =>
    mean_map (move_continuous d).measurable (fun k => ageLaw_move hp hc e _ d) _, φ, hφ, h⟩

end TetrominoDeposition.Sh.Equilibrium
