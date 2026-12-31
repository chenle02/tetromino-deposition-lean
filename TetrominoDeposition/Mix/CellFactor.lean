/-
Le Chen. The weighted sum over cells is measurable, invariant under shifts of the sites, and
its mean is at most the k-th power of the mean weight of one cell. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.CellSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {r s : Time} {i y z d : ℤ}
  {M j k : ℕ} {θ q : ℝ≥0∞} {x x' : ClockField}

lemma field_eval (p : Tag) (t : Time) : Measurable fun x : ClockField => x p t :=
  (measurable_pi_apply p).eval

lemma total_eval (i : ℤ) (t : Time) : Measurable fun x : ClockField => total x i t :=
  (field_eval (i,true) t).add (field_eval (i,false) t)

lemma rise_meas (i : ℤ) (s t : Time) : MeasurableSet {x | total x i s < total x i t} :=
  measurableSet_lt (total_eval i s) (total_eval i t)

lemma reach_meas (y z : ℤ) : MeasurableSet {x | reach (total x) 0 1 y z} := by
  have he : {x | reach (total x) 0 1 y z} =
      ⋂ i : ℤ, ⋂ _ : y ≤ i ∧ i < z ∨ z < i ∧ i ≤ y, {x | total x i 0 < total x i 1} := by
    ext x
    simp [reach]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => rise_meas i 0 1

lemma crowd_meas (M : ℕ) (y : ℤ) : MeasurableSet {x | crowdIn (total x) M y} := by
  have he : {x | crowdIn (total x) M y} = {x | total x y 0 < total x y (1/M)} ∪
      ⋃ j : ℕ, ⋃ _ : j < M, {x | pairIn (total x) M j y} := by
    ext x
    simp [crowdIn]
  rw [he]
  refine (rise_meas y _ _).union (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_)
  exact (measurableSet_le ((total_eval y _).add measurable_const) (total_eval y _)).union
    ((rise_meas y _ _).inter ((rise_meas (y+1) _ _).union (rise_meas (y-1) _ _)))

lemma quiet_meas (y z : ℤ) : MeasurableSet {x | quietIn x y z} :=
  (MeasurableSet.const _).inter (measurableSet_eq_fun (field_eval _ _) (field_eval _ _))

lemma cellWeight_meas (M : ℕ) (θ : ℝ≥0∞) (y z : ℤ) :
    Measurable fun x => cellWeight M θ x y z :=
  (Measurable.ite (quiet_meas y z) measurable_const measurable_const).add
    (Measurable.ite (reach_meas y z)
      ((Measurable.ite (crowd_meas M y) measurable_const measurable_const).add measurable_const)
      measurable_const)

lemma walkSum_meas (M : ℕ) (θ : ℝ≥0∞) (r : Time) (k : ℕ) (y : ℤ) :
    Measurable fun x => walkSum M θ x r k y := by
  induction k generalizing y with
  | zero => exact measurable_const
  | succ k ih => exact Measurable.tsum fun z =>
      ((cellWeight_meas M θ y z).comp (restart_meas _)).mul (ih z)

lemma lowEnd_le (hj : j < M) : lowEnd M j ≤ 1 := by
  refine div_le_one_of_le₀ ?_ bot_le
  exact_mod_cast hj.le

/-- The weight of a cell only reads the field up to time one. -/
lemma cellWeight_congr (hM : 0 < M) (h : ∀ p, ∀ t ≤ 1, x p t = x' p t) :
    cellWeight M θ x y z = cellWeight M θ x' y z := by
  have ht (i : ℤ) (t : Time) (h' : t ≤ 1) : total x i t = total x' i t :=
    congrArg₂ (· + ·) (h _ t h') (h _ t h')
  have hM' : (1:Time)/M ≤ 1 := by
    refine div_le_one_of_le₀ ?_ bot_le
    exact_mod_cast hM
  have h₁ : quietIn x y z ↔ quietIn x' y z := by
    unfold quietIn
    rw [h _ 0 zero_le_one,h _ 1 le_rfl]
  have h₂ : reach (total x) 0 1 y z ↔ reach (total x') 0 1 y z := by
    unfold reach
    simp only [ht _ 0 zero_le_one,ht _ 1 le_rfl]
  have h₃ (j : ℕ) (hj : j < M) : pairIn (total x) M j y ↔ pairIn (total x') M j y := by
    unfold pairIn
    simp only [ht _ _ (lowEnd_le hj),ht _ _ (show highEnd M j ≤ 1 from min_le_right _ _)]
  have h₄ : crowdIn (total x) M y ↔ crowdIn (total x') M y := by
    unfold crowdIn
    rw [ht _ 0 zero_le_one,ht _ _ hM']
    exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => h₃ j hj)
  unfold cellWeight
  simp only [h₁,h₂,h₄]

/-- The sum over k cells above r only reads the field up to r+k. -/
lemma walkSum_through (hM : 0 < M) (r : Time) (k : ℕ) (y : ℤ) {a : Time} (ha : r + k ≤ a) :
    walkSum M θ (through (fun _ => a) x) r k y = walkSum M θ x r k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc] at ha
    refine tsum_congr fun z => ?_
    rw [ih z (le_self_add.trans ha)]
    congr 1
    refine cellWeight_congr hM fun p t ht => ?_
    simp only [restart,through]
    rw [min_eq_left ((add_le_add_right ht _).trans ha),min_eq_left (le_self_add.trans ha)]

/-- The mean of the sum, from the mean weight of one cell. -/
theorem walk_mean (h : MarkedClocks α P N B) (hM : 0 < M)
    (hq : ∀ y, (∑' z, ∫⁻ ω, cellWeight M θ (clocksOf N B ω) y z ∂P) ≤ q) (r : Time) (k : ℕ)
    (y : ℤ) : (∫⁻ ω, walkSum M θ (clocksOf N B ω) r k y ∂P) ≤ q ^ k := by
  induction k generalizing y with
  | zero => simp [walkSum]
  | succ k ih =>
    let a : Tag → Time := fun _ => r + k
    have mx := clocks_meas h
    have hstep (z : ℤ) : (∫⁻ ω, cellWeight M θ (restart a (clocksOf N B ω)) y z *
        walkSum M θ (clocksOf N B ω) r k z ∂P) ≤
        (∫⁻ ω, cellWeight M θ (clocksOf N B ω) y z ∂P) * q ^ k := by
      have mw := cellWeight_meas M θ y z
      have ms := walkSum_meas M θ r k z
      have hi := (restart_independent h a).symm.comp mw ms
      have he : (fun ω => walkSum M θ (clocksOf N B ω) r k z) =
          (fun x => walkSum M θ x r k z) ∘ (through a ∘ clocksOf N B) :=
        funext fun ω => (walkSum_through hM r k z le_rfl).symm
      rw [← he] at hi
      have hl := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (mw.comp ((restart_meas a).comp mx)).aemeasurable (ms.comp mx).aemeasurable hi
      refine (hl.trans_le (mul_le_mul_right (ih z) _)).trans_eq ?_
      exact congrArg (· * q ^ k) ((restart_law h a).comp mw).lintegral_eq
    have hw : (∫⁻ ω, walkSum M θ (clocksOf N B ω) r (k+1) y ∂P) =
        ∑' z, ∫⁻ ω, cellWeight M θ (restart a (clocksOf N B ω)) y z *
          walkSum M θ (clocksOf N B ω) r k z ∂P :=
      lintegral_tsum fun z => (((cellWeight_meas M θ y z).comp ((restart_meas a).comp mx)).mul
        ((walkSum_meas M θ r k z).comp mx)).aemeasurable
    rw [hw,pow_succ']
    refine (ENNReal.tsum_le_tsum hstep).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hq y) _

/-- Move the sites of the field. -/
def slideField (d : ℤ) (x : ClockField) : ClockField := fun p => x (p.1+d,p.2)

lemma cellWeight_slide (d : ℤ) (x : ClockField) (y z : ℤ) :
    cellWeight M θ (slideField d x) y z = cellWeight M θ x (y+d) (z+d) := by
  have ht (i : ℤ) (t : Time) : total (slideField d x) i t = total x (i+d) t := rfl
  have h₁ : quietIn (slideField d x) y z ↔ quietIn x (y+d) (z+d) := by
    unfold quietIn
    exact and_congr (add_left_inj d).symm Iff.rfl
  have h₂ : reach (total (slideField d x)) 0 1 y z ↔ reach (total x) 0 1 (y+d) (z+d) := by
    constructor
    · intro h i hi
      have := h (i-d) (by omega)
      simpa [ht] using this
    · intro h i hi
      exact h (i+d) (by omega)
  have h₃ : crowdIn (total (slideField d x)) M y ↔ crowdIn (total x) M (y+d) := by
    unfold crowdIn pairIn
    simp only [ht,show y+1+d = y+d+1 by ring,show y-1+d = y+d-1 by ring]
  unfold cellWeight
  simp only [h₁,h₂,h₃]

lemma walkSum_slide (d : ℤ) (x : ClockField) (r : Time) (k : ℕ) (y : ℤ) :
    walkSum M θ (slideField d x) r k y = walkSum M θ x r k (y+d) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans (tsum_congr fun z => ?_) ((Equiv.addRight d).tsum_eq fun z =>
      cellWeight M θ (restart (fun _ => r+k) x) (y+d) z * walkSum M θ x r k z)
    rw [ih z]
    exact congrArg (· * walkSum M θ x r k (z+d))
      (cellWeight_slide d (restart (fun _ => r+k) x) y z)

end TetrominoDeposition.Mix
