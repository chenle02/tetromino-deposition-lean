/-
Le Chen. The edge up to the inverse of the defect, module 1: the
sizes of E:power-edge-size in physical units, with sites and scale read on the sticky
clock. The record `Edge` holds one triple (α, ε, T) with a bound K for K(T).
The proofs follow the modules of `Cell.Edge`, where the constants depend on the fraction.
-/
module

public import TetrominoDeposition.Cell.Edge.BoxClaim

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} {ε K T : ℝ} {t : Time}

/-- The speed at slope zero. -/
def v0 (P : Measure Film) : ℝ := velocity P frames (marks ∘ flags) 0

/-- The sticky age of a physical duration. -/
def age (α : unitInterval) (t : Time) : Time := fraction α * t

lemma age_coe (α : unitInterval) (t : Time) : ((age α t : Time) : ℝ) = α * t := by
  show ((fraction α * t : ℝ≥0) : ℝ) = (α : ℝ) * t
  rw [NNReal.coe_mul]; rfl

lemma age_le (α : unitInterval) (t : Time) : ((age α t : Time) : ℝ) ≤ t := by
  rw [age_coe]; exact mul_le_of_le_one_left t.2 α.2.2

/-- X_r over the sites within the sticky age, in physical units of reward. -/
def Xs (P : Measure Film) (α : unitInterval) (t : Time) (f : Film) : ℝ :=
  (sites (age α t)).sup' ⟨0, zero_mem_sites _⟩ fun y => max (flat frames flags t y f - t * v0 P) 0

/-- Y_r, in physical units of reward. -/
def Ys (P : Measure Film) (t : Time) (f : Film) : ℝ := max (t * v0 P - flat frames flags t 0 f) 0

/-- The scale K r^a at the sticky age r = α t, in physical units of reward. -/
def Mu (α : unitInterval) (K : ℝ) (t : Time) : ℝ := K * ((α : ℝ) * t) ^ ae / √(α : ℝ)

/-- One triple: a positive fraction, a defect ε at the edge, a horizon T with ε T ≤ 1 on the
sticky clock, and a bound K ≥ 1 for the sizes up to T. -/
structure Triple (α : unitInterval) (P : Measure Film) (ε K T : ℝ) : Prop where
  clocks : MarkedClocks α P frames flags
  pos : 0 < (α : ℝ)
  defect : 0 ≤ ε
  near : ∀ u : ℝ, 0 ≤ u →
    v0 P + α * u - ε * √(α : ℝ) * max 1 (√(α : ℝ) * u) ≤ velocity P frames (marks ∘ flags) u
  horizon : ε * T ≤ 1
  one_le : 1 ≤ K
  sizes : ∀ t : Time, 1 ≤ (α : ℝ) * t → (α : ℝ) * t ≤ T →
    ∫ f, |Xs P α t f| ^ pe ∂P ≤ Mu α K t ^ pe ∧ ∫ f, |Ys P t f| ^ pe ∂P ≤ Mu α K t ^ pe

lemma Xs_nonneg (P : Measure Film) (α : unitInterval) (t : Time) (f : Film) : 0 ≤ Xs P α t f :=
  le_trans (le_max_right _ _) (Finset.le_sup'
    (fun y => max (flat frames flags t y f - t * v0 P) 0) (zero_mem_sites _))

lemma Ys_nonneg (P : Measure Film) (t : Time) (f : Film) : 0 ≤ Ys P t f := le_max_right _ _

lemma le_Xs {y : ℤ} (hy : y ∈ sites (age α t)) (f : Film) :
    flat frames flags t y f - t * v0 P ≤ Xs P α t f :=
  (le_max_left _ _).trans (Finset.le_sup'
    (fun y => max (flat frames flags t y f - t * v0 P) 0) hy)

namespace Triple

variable (E : Triple α P ε K T)
include E

lemma root_pos : 0 < √(α : ℝ) := Real.sqrt_pos.mpr E.pos

omit E in
lemma root_le : √(α : ℝ) ≤ 1 := Real.sqrt_le_one.mpr α.2.2

lemma root_sq : √(α : ℝ) * √(α : ℝ) = α := Real.mul_self_sqrt E.pos.le

omit E in
lemma time_ge (h1 : 1 ≤ (α : ℝ) * t) : 1 ≤ (t : ℝ) :=
  h1.trans (mul_le_of_le_one_left t.2 α.2.2)

lemma scale_pos (h : 0 < (α : ℝ) * t) : 0 < Mu α K t :=
  div_pos (mul_pos (by linarith [E.one_le]) (Real.rpow_pos_of_pos h _)) E.root_pos

lemma scale_ge (h1 : 1 ≤ (α : ℝ) * t) : 1 ≤ Mu α K t := by
  have h2 : 1 ≤ ((α : ℝ) * t) ^ ae := Real.one_le_rpow h1 (by norm_num [Cell.Edge.ae])
  rw [Mu, le_div_iff₀ E.root_pos, one_mul]
  exact root_le.trans (one_le_mul_of_one_le_of_one_le E.one_le h2)

/-- The defect costs at most one unit of sticky score over any duration below the horizon. -/
lemma defect_le (hT : (α : ℝ) * t ≤ T) : ε * (α * t) ≤ 1 :=
  (mul_le_mul_of_nonneg_left hT E.defect).trans E.horizon

variable [IsProbabilityMeasure P]

lemma flat_meas (t : Time) (y : ℤ) : AEMeasurable (flat frames flags t y) P :=
  flat_aemeas E.clocks t y

lemma flat_pow (t : Time) (y : ℤ) :
    Integrable (fun f => |flat frames flags t y f - t * v0 P| ^ pe) P :=
  flat_pow_int E.clocks E.pos t y

lemma Xs_meas (t : Time) : AEMeasurable (Xs P α t) P :=
  aemeasurable_sup' _ fun y _ => ((E.flat_meas t y).sub_const _).max aemeasurable_const

lemma Ys_meas (t : Time) : AEMeasurable (Ys P t) P :=
  ((E.flat_meas t 0).const_sub _).max aemeasurable_const

lemma Xs_pow (t : Time) : Integrable (fun f => |Xs P α t f| ^ pe) P := by
  have hint := integrable_finsetSum (sites (age α t)) fun y _ => E.flat_pow t y
  refine hint.mono' ((continuous_abs.measurable.comp_aemeasurable
    (E.Xs_meas t)).pow_const pe).aestronglyMeasurable (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites (age α t)⟩
    (fun y => max (flat frames flags t y f - t * v0 P) 0)
  have hx : |Xs P α t f| ≤ |flat frames flags t y f - t * v0 P| := by
    rw [abs_of_nonneg (Xs_nonneg P α t f), Xs, he]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) hx pe).trans (Finset.single_le_sum
    (f := fun y => |flat frames flags t y f - t * v0 P| ^ pe) (fun y _ => by positivity) hy)

lemma Ys_pow (t : Time) : Integrable (fun f => |Ys P t f| ^ pe) P := by
  refine (E.flat_pow t 0).mono' ((continuous_abs.measurable.comp_aemeasurable
    (E.Ys_meas t)).pow_const pe).aestronglyMeasurable (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ pe
  rw [abs_of_nonneg (Ys_nonneg P t f)]
  exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)

end Triple

end TetrominoDeposition.Mix.Edge
