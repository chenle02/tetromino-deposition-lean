/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/CountSum.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Reader

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

/-- A counted site is reached from at least one of the two sources. -/
lemma near_finite {x : Counts} (hx : good x) {t s : Time} (hst : s ≤ t)
    (n : ℕ) (a : ℤ) (h : ℝ) :
    {i | ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i}.Finite := by
  have hf (j : ℤ) := ((((pathMaxima (3/4) (by constructor <;> norm_num)).2 x hx full).2 s t hst) j).1
  refine ((hf 0).union (hf n)).subset ?_
  intro i hi
  change ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i at hi
  by_cases h₀ : best (3/4) x full s t i 0 = ⊥
  · by_cases h₁ : best (3/4) x full s t i n = ⊥
    · have hb : total x t s n a i = ⊥ := by
        simp [total,joint,arrival,IntegerContacts.priced,IntegerContacts.arrivalScore,h₀,h₁]
      rw [hb] at hi
      exact (WithBot.coe_ne_bot (le_bot_iff.mp hi)).elim
    · exact Or.inr h₁
  · exact Or.inl h₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma count_sum (hc : Clocks P N) {t s : Time} (hst : s ≤ t)
    (n : ℕ) (a : ℤ) (h : ℝ) :
    (∫⁻ ω, {z | contact (N z) t s n a h}.indicator
      (fun z => (near (N z) t s n a h : ℝ≥0∞)) ω ∂P) =
      ∑' i : ℤ, P {ω | contact (N ω) t s n a h ∧
        ((optimum (N ω) t n a - h : ℝ) : WithBot ℝ) ≤ total (N ω) t s n a i} := by
  classical
  let E := fun i : ℤ => {ω | contact (N ω) t s n a h ∧
    ((optimum (N ω) t n a - h : ℝ) : WithBot ℝ) ≤ total (N ω) t s n a i}
  have he (i : ℤ) : NullMeasurableSet (E i) P := counted_null hc hst n a h i
  have hm (i : ℤ) : AEMeasurable ((E i).indicator (1 : Ω → ℝ≥0∞)) P :=
    aemeasurable_one.indicator₀ (he i)
  refine Eq.trans ?_ (tsum_congr fun i => lintegral_indicator_one₀ (he i))
  rw [← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [(depth_and_good hc).2] with ω hω
  have hf := near_finite hω hst n a h
  by_cases hC : contact (N ω) t s n a h
  · rw [indicator_of_mem (show ω ∈ {z | contact (N z) t s n a h} from hC)]
    have hi (i : ℤ) : ω ∈ E i ↔ i ∈ hf.toFinset := by
      rw [Finite.mem_toFinset]
      exact and_iff_right hC
    rw [tsum_eq_sum (s := hf.toFinset) (fun i hni => indicator_of_notMem (mt (hi i).mp hni) _)]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
      (fun i hfi => indicator_of_mem ((hi i).mpr hfi) _)]
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,near,ncard_eq_toFinset_card _ hf]
  · rw [indicator_of_notMem (show ω ∉ {z | contact (N z) t s n a h} from hC)]
    symm
    exact tsum_eq_zero_iff.mpr fun i => indicator_of_notMem (fun hωi : ω ∈ E i => hC hωi.1) _

/-- The expected count on the contact is measurable up to a null set
of cut times. -/
lemma mean_near_ae (hc : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) (h : ℝ) :
    AEMeasurable (fun s : ℝ => ∫⁻ ω, {z | contact (N z) t s.toNNReal n a h}.indicator
      (fun z => (near (N z) t s.toNNReal n a h : ℝ≥0∞)) ω ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := by
  have hm : AEMeasurable (fun r : ℝ => ∑' i : ℤ, P {ω |
      contact (N ω) t r.toNNReal n a h ∧
      ((optimum (N ω) t n a - h : ℝ) : WithBot ℝ) ≤ total (N ω) t r.toNNReal n a i})
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
    AEMeasurable.tsum (counted_prob_ae hc t n a h)
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (count_sum hc (Real.toNNReal_le_iff_le_coe.mpr hs.2) n a h).symm

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
