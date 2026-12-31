/-
Le Chen. T:goe-flat by the short route: every model with fair weights has a limit.
-/
module

public import TetrominoDeposition.Goe.GeoTight
public import TetrominoDeposition.Goe.CandidateExtract
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- The dyadic durations in (0,1]. -/
def Durations : Set ℝ := {h | IsDyadic h ∧ 0 < h ∧ h ≤ 1}

lemma one_mem : (1 : ℝ) ∈ Durations := ⟨⟨1, 0, by norm_num⟩, one_pos, le_rfl⟩

lemma durations_range : ∃ d : ℕ → ℝ, Durations = range d := by
  refine Set.Countable.exists_eq_range ?_ ⟨1, one_mem⟩
  refine (countable_range fun p : ℕ × ℕ => (p.1 : ℝ) / 2 ^ p.2).mono ?_
  rintro h ⟨⟨m, j, rfl⟩, -⟩
  exact ⟨(m, j), rfl⟩

/-- **T6a.** Every model with fair weights has a limit, from the point tail and the modulus. -/
theorem limitExists (hP : PointTail) (hM : LatticeModulus) : LimitExists := by
  intro T _ μ _ w hw
  obtain ⟨d, hd⟩ := durations_range
  have dur (a : ℕ) : d a ∈ Durations := hd ▸ mem_range_self a
  have code {h : ℝ} (hh : h ∈ Durations) : ∃ a, d a = h := by rwa [hd] at hh
  let J (m : ℕ) (τ : T) : ℕ → Family := fun a k => boxCell (d a) ((k : ℝ) + 1) m (w τ)
  have m₁ (m a k : ℕ) : AEMeasurable (fun τ => J m τ a k) μ :=
    ((boxCell_measurable _ _ m).comp hw.measurable).aemeasurable
  have m₂ (m a : ℕ) : AEMeasurable (fun τ => J m τ a) μ := aemeasurable_pi_iff.2 (m₁ m a)
  have m₃ (m : ℕ) : AEMeasurable (J m) μ := aemeasurable_pi_iff.2 (m₂ m)
  have tight (a : ℕ) : IsTightMeasureSet (range fun m => μ.map fun τ => J m τ a) :=
    tight_product (fun m k => m₁ m a k) fun k =>
      boxCell_tight hP hM (dur a).2.1 (dur a).2.2 (by linarith [k.cast_nonneg (α := ℝ)]) hw
  obtain ⟨φ, hφ, ν, pν, lim⟩ := subsequence m₃ (tight_product m₂ tight)
  have good (a : ℕ) : ∀ᵐ e ∂ν, e a ∈ Consistent := by
    have cl : IsClosed {e : ℕ → Family | e a ∈ Consistent} :=
      Consistent.closed.preimage (continuous_apply a)
    have h₁ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto cl
    have h₂ (m : ℕ) : (μ.map (J (φ m))) {e : ℕ → Family | e a ∈ Consistent} = 1 := by
      rw [Measure.map_apply_of_aemeasurable (m₃ _) cl.measurableSet,
        show J (φ m) ⁻¹' {e | e a ∈ Consistent} = univ from eq_univ_of_forall fun τ k z => rfl,
        measure_univ]
    have h₃ : 1 ≤ ν {e : ℕ → Family | e a ∈ Consistent} := by simpa [h₂] using h₁
    exact mem_ae_iff_prob_eq_one cl.measurableSet |>.2 (prob_le_one.antisymm h₃)
  classical
  let step (h : ℝ) (e : ℕ → Family) : ℝ → ℝ → ℝ :=
    if hh : h ∈ Durations then join (e (code hh).choose) else fun x y =>
      h ^ (1 / 3 : ℝ) * join (e (code one_mem).choose) (x / h ^ (2 / 3 : ℝ)) (y / h ^ (2 / 3 : ℝ))
  have step_on {h : ℝ} (hh : h ∈ Durations) (e : ℕ → Family) :
      step h e = join (e (code hh).choose) := dite_eq_left hh
  have step_off {h : ℝ} (hh : h ∉ Durations) (e : ℕ → Family) : step h e = fun x y =>
      h ^ (1 / 3 : ℝ) * join (e (code one_mem).choose) (x / h ^ (2 / 3 : ℝ))
        (y / h ^ (2 / 3 : ℝ)) := dite_eq_right hh
  refine ⟨φ, ℕ → Family, inferInstance, ν, pν, step, hφ, fun h _ => ?_, fun h _ e => ?_, ?_, ?_⟩
  · by_cases hh : h ∈ Durations
    · rw [show step h = fun e => join (e (code hh).choose) from funext (step_on hh)]
      exact join_measurable.comp
        (measurable_pi_apply (X := fun _ : ℕ => Family) (code hh).choose)
    · rw [show step h = _ from funext (step_off hh)]
      refine Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
      have m₄ : Measurable fun e : ℕ → Family => join (e (code one_mem).choose) :=
        join_measurable.comp (measurable_pi_apply (X := fun _ : ℕ => Family) _)
      exact ((measurable_pi_apply (y / h ^ (2 / 3 : ℝ))).comp
        ((measurable_pi_apply (x / h ^ (2 / 3 : ℝ))).comp m₄)).const_mul _
  · by_cases hh : h ∈ Durations
    · rw [step_on hh]; exact join_continuous _
    · rw [step_off hh]
      exact ((join_continuous (e (code one_mem).choose)).comp (f := fun p : ℝ × ℝ =>
        (p.1 / h ^ (2 / 3 : ℝ), p.2 / h ^ (2 / 3 : ℝ))) (by fun_prop)).const_mul _
  · intro h dy h₀ h₁ R hR
    have hh : h ∈ Durations := ⟨dy, h₀, h₁⟩
    have ha := (code hh).choose_spec
    set a := (code hh).choose with haD
    obtain ⟨k, hk⟩ := exists_nat_ge R
    have hk' : R ≤ (k : ℝ) + 1 := by linarith
    refine ⟨fun m τ => boxCell h R (φ m) (w τ),
      fun e => if e a ∈ Consistent then (e a k).comp (widen hk') else 0, fun e x y => ?_, ?_, ?_⟩
    · rw [step_on hh, ← haD]
      by_cases he : e a ∈ Consistent
      · simp only [he, ite_true]
        exact (join_eq he k (widen hk' (x, y))).symm
      · simp only [he, ite_false]
        rw [join_not he]; rfl
    · have g : Continuous fun e : ℕ → Family => (e a k).comp (widen hk') :=
        (ContinuousMap.continuous_precomp _).comp ((continuous_apply k).comp (continuous_apply a))
      refine (lim.continuous_comp g).congr (fun m => .of_forall fun τ => ?_) ?_
      · refine ContinuousMap.ext fun z => ?_
        change cellField (d a) (φ m) (w τ) z.1 z.2 = cellField h (φ m) (w τ) z.1 z.2
        rw [ha]
      · filter_upwards [good a] with e he
        simp [he]
    · intro ε hε
      have z (m : ℕ) : {τ | ¬ SliceNear h R ε (φ m) (w τ) (boxCell h R (φ m) (w τ))} = ∅ := by
        refine eq_empty_of_forall_notMem fun τ hτ => hτ fun i j hi hj => ?_
        change |_ - cellField h (φ m) (w τ) (site _ 0 i) (site _ _ j)| ≤ ε
        rw [cellField_site, sub_self, abs_zero]
        exact hε.le
      simp only [z, measure_empty]
      exact tendsto_const_nhds
  · intro h h₀ hn e x y
    have hh : h ∉ Durations := fun k => hn ⟨k.1, k.2.2⟩
    rw [step_off hh, step_on one_mem]

end Geo
end TetrominoDeposition.Goe
