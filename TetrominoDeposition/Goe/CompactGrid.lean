/-
Le Chen. T:goe-flat, L:goe-compact, step 3, the interpolation: it is continuous, and it is a convex
combination of the values at integer points at distance at most one. No probability. Book, Chapter
18.
-/
module

public import TetrominoDeposition.Goe.CompactTarget
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.LocallyFinite

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Goe

open Cell (AxisZ)

/-- Linear interpolation in one real variable. -/
def oneLinear (g : ℤ → ℝ) (t : ℝ) : ℝ := (1 - Int.fract t) * g ⌊t⌋ + Int.fract t * g (⌊t⌋ + 1)

lemma oneLinear_on (g : ℤ → ℝ) {k : ℤ} {t : ℝ} (h : t ∈ Icc (k : ℝ) (k + 1)) :
    oneLinear g t = (1 - (t - k)) * g k + (t - k) * g (k + 1) := by
  rcases h.2.eq_or_lt with e | e
  · have : t = ((k + 1 : ℤ) : ℝ) := by push_cast; exact e
    subst this
    simp [oneLinear]
  · have : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨h.1, e⟩
    rw [oneLinear, Int.fract, this]

/-- Interpolation of a sequence of continuous functions at a continuous real parameter. -/
lemma oneLinear_cont {Y : Type*} [TopologicalSpace Y] {g : ℤ → Y → ℝ} {τ : Y → ℝ}
    (hg : ∀ k, Continuous (g k)) (hτ : Continuous τ) :
    Continuous fun y => oneLinear (fun k => g k y) (τ y) := by
  have lf : LocallyFinite fun k : ℤ => Icc (k : ℝ) (k + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id))
  refine (lf.preimage_continuous hτ).continuous ?_ (fun k => isClosed_Icc.preimage hτ) fun k => ?_
  · refine eq_univ_of_forall fun y => mem_iUnion.2 ⟨⌊τ y⌋, Int.floor_le _, ?_⟩
    exact (Int.lt_floor_add_one _).le
  · have h : Continuous fun y => (1 - (τ y - k)) * g k y + (τ y - k) * g (k + 1) y := by
      have := hg k
      have := hg (k + 1)
      fun_prop
    exact h.continuousOn.congr fun y hy => oneLinear_on _ hy

/-- The four coordinates one after the other. -/
lemma fourLinear_nested (U : (Fin 4 → ℤ) → ℝ) (p : Fin 4 → ℝ) :
    fourLinear U p = oneLinear (fun a => oneLinear (fun b => oneLinear (fun c =>
      oneLinear (fun d => U ![a, b, c, d]) (p 3)) (p 2)) (p 1)) (p 0) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun _ => rfl
      right_inv := fun f => by funext a; fin_cases a <;> rfl }
  have v (f : Fin 4 → Bool) : (U fun a => ⌊p a⌋ + if f a then 1 else 0) =
      U ![⌊p 0⌋ + if f 0 then 1 else 0, ⌊p 1⌋ + if f 1 then 1 else 0,
        ⌊p 2⌋ + if f 2 then 1 else 0, ⌊p 3⌋ + if f 3 then 1 else 0] := by
    congr 1; funext a; fin_cases a <;> rfl
  unfold fourLinear
  simp only [v]
  rw [← e.sum_comp]
  have e0 (x) : e x 0 = x.1 := rfl
  have e1 (x) : e x 1 = x.2.1 := rfl
  have e2 (x) : e x 2 = x.2.2.1 := rfl
  have e3 (x) : e x 3 = x.2.2.2 := rfl
  simp only [Fin.prod_univ_four, e0, e1, e2, e3, Fintype.sum_prod_type, Fintype.sum_bool,
    oneLinear, ite_true, Bool.false_eq_true, ite_false, add_zero]
  ring

lemma fourLinear_cont (U : (Fin 4 → ℤ) → ℝ) : Continuous (fourLinear U) := by
  rw [show fourLinear U = _ from funext (fourLinear_nested U)]
  exact oneLinear_cont (fun a => oneLinear_cont (fun b => oneLinear_cont (fun c =>
    oneLinear_cont (fun d => continuous_const) (continuous_apply 3)) (continuous_apply 2))
      (continuous_apply 1)) (continuous_apply 0)

/-- The centred and scaled interpolation of any values is continuous. -/
lemma field_cont (U : (Fin 4 → ℤ) → ℝ) (c n : ℝ) : Continuous fun z : Fin 4 → ℝ =>
    (fourLinear U ![n * z 0, n ^ (2 / 3 : ℝ) * z 1, n * z 2, n ^ (2 / 3 : ℝ) * z 3] -
      c * n * (z 2 - z 0)) / n ^ (1 / 3 : ℝ) := by
  refine ((((fourLinear_cont U).comp ?_)).sub ?_).div_const _
  · refine continuous_pi fun a => ?_
    fin_cases a <;> simp <;> fun_prop
  · fun_prop

lemma rescaledField_cont (X : AxisZ) (c n : ℝ) : Continuous (rescaledField X c n) :=
  field_cont _ c n

/-! ### Weights -/

/-- The weight of one of the sixteen integer points. -/
def vertexWeight (p : Fin 4 → ℝ) (e : Fin 4 → Bool) : ℝ :=
  ∏ a, if e a then Int.fract (p a) else 1 - Int.fract (p a)

/-- One of the sixteen integer points. -/
def vertex (p : Fin 4 → ℝ) (e : Fin 4 → Bool) (a : Fin 4) : ℤ := ⌊p a⌋ + if e a then 1 else 0

lemma vertexWeight_nonneg (p : Fin 4 → ℝ) (e : Fin 4 → Bool) : 0 ≤ vertexWeight p e :=
  Finset.prod_nonneg fun a _ => by
    split
    · exact Int.fract_nonneg _
    · linarith [Int.fract_lt_one (p a)]

lemma vertexWeight_sum (p : Fin 4 → ℝ) : ∑ e, vertexWeight p e = 1 := by
  have := (Fintype.prod_sum fun (a : Fin 4) (b : Bool) =>
    if b then Int.fract (p a) else 1 - Int.fract (p a)).symm
  unfold vertexWeight
  rw [this]
  simp

lemma vertex_near (p : Fin 4 → ℝ) (e : Fin 4 → Bool) (a : Fin 4) : |p a - vertex p e a| ≤ 1 := by
  have h1 := Int.floor_le (p a)
  have h2 := Int.lt_floor_add_one (p a)
  unfold vertex
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith

lemma oneLinear_id (t : ℝ) : oneLinear (fun k => (k : ℝ)) t = t := by
  rw [oneLinear]
  have := Int.floor_add_fract t
  push_cast
  linear_combination this

lemma oneLinear_const (x t : ℝ) : oneLinear (fun _ => x) t = x := by rw [oneLinear]; ring

/-- The interpolation reproduces one coordinate. -/
lemma vertexWeight_coord (p : Fin 4 → ℝ) (a : Fin 4) :
    ∑ e, vertexWeight p e * vertex p e a = p a := by
  have h : ∑ e, vertexWeight p e * vertex p e a = fourLinear (fun k => (k a : ℝ)) p := rfl
  rw [h, fourLinear_nested]
  fin_cases a <;> simp [oneLinear_const, oneLinear_id]

/-- The physical coordinates of a point. -/
def physicalPoint (n : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![n * z 0, n ^ (2 / 3 : ℝ) * z 1, n * z 2, n ^ (2 / 3 : ℝ) * z 3]

/-- The reward F_n at an integer point. -/
def gridValue (X : AxisZ) (c n : ℝ) (k : Fin 4 → ℤ) : ℝ :=
  rescaledReward X c n (k 0 / n) (k 2 / n) (k 1) (k 3)

/-- I_n is a convex combination of values of F_n. -/
lemma rescaledField_convex (X : AxisZ) (c : ℝ) {n : ℝ} (hn : 0 < n) (z : Fin 4 → ℝ) :
    rescaledField X c n z = ∑ e, vertexWeight (physicalPoint n z) e *
      gridValue X c n (vertex (physicalPoint n z) e) := by
  set p := physicalPoint n z with hp
  have e0 : n * z 0 = p 0 := rfl
  have e2 : n * z 2 = p 2 := rfl
  have g (k : Fin 4 → ℤ) : gridValue X c n k =
      (cutReward X (k 0) (k 2) (k 1) (k 3) - c * k 2 + c * k 0) / n ^ (1 / 3 : ℝ) := by
    rw [gridValue, rescaledReward, mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne']
    congr 1
    field_simp
    ring
  have key : ∑ e, vertexWeight p e * gridValue X c n (vertex p e) =
      (∑ e, vertexWeight p e * cutReward X (vertex p e 0) (vertex p e 2) (vertex p e 1)
        (vertex p e 3) - c * ∑ e, vertexWeight p e * vertex p e 2 +
        c * ∑ e, vertexWeight p e * vertex p e 0) / n ^ (1 / 3 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by rw [g]; ring
  rw [key, vertexWeight_coord, vertexWeight_coord]
  change (∑ e, vertexWeight p e * cutReward X (vertex p e 0) (vertex p e 2) (vertex p e 1)
        (vertex p e 3) - c * n * (z 2 - z 0)) / _ = _
  rw [← e0, ← e2]
  congr 1
  ring

/-- Two convex combinations are as close as their entries. -/
lemma convex_close {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {w' : J → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h0' : ∀ j, 0 ≤ w' j) (h1 : ∑ i, w i = 1) (h1' : ∑ j, w' j = 1)
    {f : I → ℝ} {g : J → ℝ} {A : ℝ} (h : ∀ i j, |f i - g j| ≤ A) :
    |∑ i, w i * f i - ∑ j, w' j * g j| ≤ A := by
  have e : ∑ i, w i * f i - ∑ j, w' j * g j = ∑ i, ∑ j, w i * w' j * (f i - g j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, h1', mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, h1, one_mul]
  rw [e]
  calc |∑ i, ∑ j, w i * w' j * (f i - g j)| ≤ ∑ i, ∑ j, w i * w' j * A :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (h0 i) (h0' j))]
            exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (h0 i) (h0' j))))
    _ = A := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, h1', mul_one, h1, one_mul]

end TetrominoDeposition.Goe
