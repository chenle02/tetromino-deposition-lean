/-
Le Chen. The independent stationary input and the clocks translate together,
preserving the common-clock gradient difference. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.GradientShift
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical Ages Speed

/-- The signed excess of the stationary gradient over the flat one. -/
def gap (t : Time) (j : ℤ) (q : Profile ℝ × Counts) : ℝ :=
  grad (run 1 q.2 full 0 q.1 t) j - grad (xi 1 q.2 t 0) j

lemma gap_meas (t : Time) (j : ℤ) : Measurable (gap t j) := by
  have hf : ∀ k : ℤ, Measurable (fun q : Profile ℝ × Counts => xi 1 q.2 t 0 k) :=
    fun k => (run_meas t k).comp
      ((measurable_const (a := (fun x : ℤ => (0:ℝ) * x))).prodMk measurable_snd)
  exact ((run_meas t (j+1)).sub (run_meas t j)).sub ((hf (j+1)).sub (hf j))

lemma gap_translate {n : Counts} (hn : good n) (p : Profile ℝ) (t : Time) (j : ℤ) :
    gap t j (p,n) = gap t 0 (repin (shift j p), shift j n) := by
  have hf : ∀ k : ℤ, xi 1 (shift j n) t 0 k = xi 1 n t 0 (k+j) := by
    intro k
    simp only [xi, zero_mul]
    exact run_translate hn t 0 j k
  simp only [gap, grad, run_repin hn, hf, zero_add]
  rw [add_comm (1:ℤ) j]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)}

lemma gap_law (hN : Clocks P N)
    (hs : ∀ d : ℤ, HasLaw (fun p => repin (shift d p)) ν ν)
    (t : Time) (j : ℤ) :
    IdentDistrib (fun z : Profile ℝ × Ω => gap t j (z.1, N z.2))
      (fun z : Profile ℝ × Ω => gap t 0 (z.1, N z.2)) (ν.prod P) (ν.prod P) := by
  have hc := clock_translate hN j
  have hr := hs j
  have hl : IdentDistrib
      (Prod.map (fun p => repin (shift j p)) (fun ω => shift j (N ω)))
      (Prod.map id N) (ν.prod P) (ν.prod P) := by
    refine ⟨hr.aemeasurable.prodMap hc.aemeasurable_fst,
      aemeasurable_id.prodMap hc.aemeasurable_snd, ?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable ν P hr.aemeasurable hc.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable ν P aemeasurable_id hc.aemeasurable_snd,
      hr.map_eq, hc.map_eq, Measure.map_id]
  have h := hl.comp (gap_meas t 0)
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans h
  have hg : ∀ᵐ z ∂ν.prod P, good (N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2
  filter_upwards [hg] with z hz
  exact (gap_translate hz z.1 t j).symm

/-- A bound at zero controls each signed summand of the telescope.
Measurability of the sign comes from the two flow readers. -/
lemma gap_cost (hN : Clocks P N)
    (hs : ∀ d : ℤ, HasLaw (fun p => repin (shift d p)) ν ν)
    (t : Time) {e : ℝ}
    (hz : let D := fun p : Profile ℝ × Ω =>
            |grad (run 1 (N p.2) full 0 p.1 t) 0 - anchorBond N t 0 0 p.2|
          Integrable D (ν.prod P) ∧ (∫ p, D p ∂ν.prod P) ≤ e) (j : ℤ) :
    let Z := fun z : Profile ℝ × Ω => gap t j (z.1, N z.2)
    Integrable Z (ν.prod P) ∧ (∫ z, |Z z| ∂ν.prod P) ≤ e := by
  have hl := gap_law hN hs t j
  refine ⟨hl.integrable_iff.mpr ?_,
    ((hl.comp continuous_abs.measurable).integral_eq).trans_le hz.2⟩
  apply (integrable_norm_iff hl.aemeasurable_snd.aestronglyMeasurable).mp
  simp only [Real.norm_eq_abs]
  exact hz.1

end TetrominoDeposition.Sh.Duration
