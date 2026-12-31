module

public import TetrominoDeposition.Cell.DirectionExtreme
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {n : Counts} {m : Bits} {t : Time} {a : ℝ} {p q : ℤ × ℤ}

lemma mirror
    (hr : Extreme (reflectCounts n) (marks (reflectBits m)) t a true p)
    (hl : Extreme n (marks m) t a false q) : p.1 = -q.1 := by
  have eq : height (reflectCounts n) (marks (reflectBits m)) t 0 0 =
      height n (marks m) t 0 0 := by
    rw [ht_zero, ht_zero, (cell_reflection n m (initialWindow t)).2, neg_zero, neg_zero]
  have rwgt := hr.actual
  rw [reflect_weights,neg_zero] at rwgt
  have lwgt : q.2 ∈ weightsAt (reflectCounts n) (marks (reflectBits m)) 0 t (-q.1) 0 := by
    rw [reflect_weights,neg_neg,neg_zero]
    exact hl.actual
  have h₁ := hl.bound _ _ rwgt (eq ▸ hr.close)
  have h₂ := hr.bound _ _ lwgt (eq.symm ▸ hl.close)
  simp only [orient, Bool.false_eq_true, ↓reduceIte, neg_neg] at h₁ h₂
  exact h₁.antisymm h₂

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

def chosen (N : Ω → Counts) (M : Ω → Bits) (t : Time) (a : ℝ) (τ : Bool) (ω : Ω) :=
  select t a τ (N ω,marks (M ω))

def start (N : Ω → Counts) (M : Ω → Bits) (t : Time) (a : ℝ) (τ : Bool) (ω : Ω) : ℝ :=
  (chosen N M t a τ ω).1

def reward (N : Ω → Counts) (M : Ω → Bits) (t : Time) (a : ℝ) (τ : Bool) (ω : Ω) : ℝ :=
  (chosen N M t a τ ω).2

omit [IsProbabilityMeasure P] in
lemma chosen_meas (hp : MarkedClocks α P N M) (t : Time) (a : ℝ) (τ : Bool) :
    Measurable (chosen N M t a τ) :=
  (meas_select t a τ).comp (hp.1.1.prodMk (marks_meas.comp hp.2.1))

/-- Reflection interchanges the extrema. This symmetrizes the two
directions without any tie-breaking assumption on a coin. -/
lemma opposite (hp : MarkedClocks α P N M) (t : Time) (ha : 0 ≤ a) :
    (∫ ω, start N M t a true ω ∂P) = -(∫ ω, start N M t a false ω ∂P) := by
  let read := fun r : Counts × Bits => (select t a true (r.1, marks r.2)).1
  have hm : Measurable read :=
    ((meas_select t a true).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))).fst
  have eq := ((spatial_record_law hp).comp hm).comp
    (show Measurable (fun x : ℤ => (x:ℝ)) from measurable_of_countable _)
  rw [← integral_neg]
  refine eq.integral_eq.symm.trans (integral_congr_ae ?_)
  filter_upwards [search_event hp.1,search_event (reflect_inputs hp).1] with ω hw hr
  have e := mirror (selected hr.1 hr.2 (marks (reflectBits (M ω))) t ha true)
    (selected hw.1 hw.2 (marks (M ω)) t ha false)
  change ((select t a true (reflectCounts (N ω),marks (reflectBits (M ω)))).1:ℝ) =
    -((select t a false (N ω,marks (M ω))).1:ℝ)
  exact_mod_cast e

end TetrominoDeposition.Cell.Direction
