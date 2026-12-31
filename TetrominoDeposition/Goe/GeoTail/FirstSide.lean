/-
Le Chen. T4 of the short route, fifth part: the first side of a maximizing path in the
stationary model. The best bottom-first path beats the best left-first path with a probability
bounded by a second difference of the potential.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Quadrant
public import TetrominoDeposition.Goe.GeoTail.Shape
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The configuration without its left edges. Its height is that of the best bottom-first path. -/
def noLeft (x : Slot m n → ℕ) : Slot m n → ℕ := Sum.elim (fun k => x (.inl k))
  (Sum.elim (fun _ => 0) fun k => x (.inr (.inr k)))

/-- The configuration without its bottom edges. -/
def noBot (x : Slot m n → ℕ) : Slot m n → ℕ := Sum.elim (fun _ => 0) fun k => x (.inr k)

/-- The height is the larger one of the two heights with one side removed. -/
theorem height_max (x : Slot m n → ℕ) (p q : ℕ) :
    height x p q = max (height (noLeft x) p q) (height (noBot x) p q) := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => simp [height]
    | succ q iq =>
      have : height (noLeft x) 0 q = 0 := by
        clear iq
        induction q with
        | zero => rw [height]
        | succ q iq => rw [height, iq]; rfl
      rw [height, height, height, iq, this]
      change _ = max (0 + 0) (_ + x (left q))
      omega
  | succ p ip =>
    induction q with
    | zero =>
      have : height (noBot x) p 0 = 0 := by
        clear ip
        induction p with
        | zero => rw [height]
        | succ p ip => rw [height, ip]; rfl
      rw [height, height, height, ip, this]
      change _ = max (_ + x (bot p)) (0 + 0)
      omega
    | succ q iq =>
      rw [height, height, height, ip, iq]
      change _ = max (_ + x (cell p q)) (_ + x (cell p q))
      omega

/-- The ratio of the label edges at the parameter x. -/
def labelRatio (x : ℝ) : ℝ := 3 / 4 * Real.exp (-x)

/-- The ratio of the other edges at the parameter x. -/
def keepRatio (x : ℝ) : ℝ := 2 / 3 * Real.exp x

lemma labelRatio_mem {x : ℝ} (h : |x| ≤ 1 / 10) : 0 < labelRatio x ∧ labelRatio x < 1 :=
  ⟨by unfold labelRatio; positivity, by have := (ratio_near h).1; unfold labelRatio; linarith⟩

lemma keepRatio_mem {x : ℝ} (h : |x| ≤ 1 / 10) : 0 < keepRatio x ∧ keepRatio x < 1 :=
  ⟨by unfold keepRatio; positivity, by have := (ratio_near h).2; unfold keepRatio; linarith⟩

lemma ratio_mul (x : ℝ) : labelRatio x * keepRatio x = 1 / 2 := by
  rw [labelRatio, keepRatio, show 3 / 4 * Real.exp (-x) * (2 / 3 * Real.exp x) =
    1 / 2 * (Real.exp (-x) * Real.exp x) by ring, ← Real.exp_add]
  simp

/-- The model with parameter x on the bottom and y on the left. -/
def mixedModel (m n : ℕ) (x y : ℝ) : Measure (Slot m n → ℕ) :=
  model m n (labelRatio x) (keepRatio y) (1 / 2)

lemma model_prob {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    IsProbabilityMeasure (model m n a b (1 / 2)) := by
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b (1 / 2) l)) := by
    rcases l with l | l | l
    exacts [geo_prob ha.1.le ha.2, geo_prob hb.1.le hb.2,
      geo_prob (s := 1 / 2) (by norm_num) (by norm_num)]
  unfold model
  infer_instance

/-- **The exact moment in the two parameters**, for either order of them. -/
theorem moment_pot {x y : ℝ} (hx : |x| ≤ 1 / 10) (hy : |y| ≤ 1 / 10) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((y - x) * height ω (m + 1) (n + 1))) ∂mixedModel m n y x =
      ENNReal.ofReal (Real.exp (pot (m + 1) (n + 1) y - pot (m + 1) (n + 1) x)) := by
  obtain ⟨a0, a1⟩ := labelRatio_mem hx
  obtain ⟨a0', a1'⟩ := labelRatio_mem hy
  obtain ⟨b0, b1⟩ := keepRatio_mem hx
  obtain ⟨_, b1'⟩ := keepRatio_mem hy
  have bt : keepRatio x * Real.exp (y - x) = keepRatio y := by
    rw [keepRatio, mul_assoc, ← Real.exp_add]; congr 2; ring
  have mom := height_moment (m := m) (n := n) (t := Real.exp (y - x)) a0 a1 b0 b1 a0' a1'
    (Real.exp_pos _) (by rw [labelRatio, mul_assoc, ← Real.exp_add]; congr 2; ring)
    (by rwa [bt])
  rw [ratio_mul, bt] at mom
  have e (ω : Slot m n → ℕ) : Real.exp ((y - x) * height ω (m + 1) (n + 1)) =
      Real.exp (y - x) ^ height ω (m + 1) (n + 1) := by
    rw [← Real.exp_natCast_mul, mul_comm]
  simp_rw [e]
  rw [mixedModel, mom]
  congr 1
  have p1 : (0 : ℝ) < (1 - labelRatio y) / (1 - labelRatio x) :=
    div_pos (by linarith) (by linarith)
  have p2 : (0 : ℝ) < (1 - keepRatio x) / (1 - keepRatio y) :=
    div_pos (by linarith) (by linarith)
  rw [← Real.exp_log p1, ← Real.exp_log p2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    ← Real.exp_add, Real.log_div (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith), pot, pot]
  congr 1
  unfold labelRatio keepRatio
  push_cast
  ring

/-- The laws of the slots without the left edges. -/
def bareLaw (a : ℝ) : Slot m n → Measure ℕ :=
  Sum.elim (fun _ => geo a) (Sum.elim (fun _ => Measure.dirac 0) fun _ => geo (1 / 2))

/-- Without the left edges the law of the left edges does not matter. -/
lemma noLeft_law {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    (model m n a b (1 / 2)).map noLeft = Measure.pi (bareLaw a) := by
  let f : Slot m n → ℕ → ℕ := Sum.elim (fun _ => id) (Sum.elim (fun _ _ => 0) fun _ => id)
  have hf : (noLeft : (Slot m n → ℕ) → Slot m n → ℕ) = fun x l => f l (x l) := by
    funext x l
    rcases l with l | l | l <;> rfl
  have key (l : Slot m n) : (geo (ratio a b (1 / 2) l)).map (f l) = bareLaw a l := by
    rcases l with l | l | l
    · exact Measure.map_id
    · have := geo_prob hb.1.le hb.2
      change (geo b).map (fun _ => 0) = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    · exact Measure.map_id
  have sf (l : Slot m n) : SigmaFinite ((geo (ratio a b (1 / 2) l)).map (f l)) := by
    rw [key]
    rcases l with l | l | l
    · have := geo_prob ha.1.le ha.2
      change SigmaFinite (geo a); infer_instance
    · change SigmaFinite (Measure.dirac 0); infer_instance
    · have := geo_prob (s := 1 / 2) (by norm_num) (by norm_num)
      change SigmaFinite (geo (1 / 2)); infer_instance
  rw [hf, model, Measure.pi_map_pi fun l => (measurable_of_countable (f l)).aemeasurable]
  exact congrArg Measure.pi (funext key)

/-- **The first side**. With the parameter x - r on the bottom and x on the left,
the square of the probability that the best path may start along the bottom. -/
theorem bottom_first {x r : ℝ} (r0 : 0 ≤ r) (h0 : |x| ≤ 1 / 10) (h1 : |x - r| ≤ 1 / 10)
    (h2 : |x - 2 * r| ≤ 1 / 10) :
    mixedModel m n (x - r) x {ω | height (noBot ω) (m + 1) (n + 1) ≤
        height (noLeft ω) (m + 1) (n + 1)} ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * pot (m + 1) (n + 1) (x - r) - pot (m + 1) (n + 1) x -
        pot (m + 1) (n + 1) (x - 2 * r))) := by
  set P := mixedModel m n (x - r) x with hP
  set D : (Slot m n → ℕ) → ℕ := fun ω => height ω (m + 1) (n + 1)
  set H : (Slot m n → ℕ) → ℕ := fun ω => height (noLeft ω) (m + 1) (n + 1)
  set f : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (r / 2 * H ω))
  set g : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(r / 2) * D ω))
  set A := {ω : Slot m n → ℕ | height (noBot ω) (m + 1) (n + 1) ≤
    height (noLeft ω) (m + 1) (n + 1)}
  have mA : MeasurableSet A := (to_countable A).measurableSet
  have on (ω : Slot m n → ℕ) (h : ω ∈ A) : f ω * g ω = 1 := by
    have : D ω = H ω := by
      change height ω _ _ = _
      rw [height_max]
      exact max_eq_left h
    simp only [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, this]
    simp
  have cs : P A ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
    calc P A = ∫⁻ ω in A, f ω * g ω ∂P := by
          rw [setLIntegral_congr_fun mA on]; simp
      _ ≤ ∫⁻ ω, f ω * g ω ∂P := setLIntegral_le_lintegral _ _
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  have sq (c : ℝ) (k : ℕ) : ENNReal.ofReal (Real.exp (c / 2 * k)) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (c * k)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have If : ∫⁻ ω, f ω ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp
      (pot (m + 1) (n + 1) (x - r) - pot (m + 1) (n + 1) (x - 2 * r))) := by
    let F : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (r * D ω))
    have mF : Measurable F := measurable_of_countable _
    have mN : Measurable (noLeft : (Slot m n → ℕ) → Slot m n → ℕ) := measurable_of_countable _
    calc ∫⁻ ω, f ω ^ (2 : ℝ) ∂P = ∫⁻ ω, F (noLeft ω) ∂P := lintegral_congr fun ω => sq r _
      _ = ∫⁻ ω, F (noLeft ω) ∂mixedModel m n (x - r) (x - 2 * r) := by
          rw [← lintegral_map mF mN, ← lintegral_map mF mN, hP, mixedModel, mixedModel,
            noLeft_law (labelRatio_mem h1) (keepRatio_mem h0),
            noLeft_law (labelRatio_mem h1) (keepRatio_mem h2)]
      _ ≤ ∫⁻ ω, F ω ∂mixedModel m n (x - r) (x - 2 * r) := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) r0
          change height (noLeft ω) (m + 1) (n + 1) ≤ height ω (m + 1) (n + 1)
          rw [height_max ω]
          exact le_max_left _ _
      _ = _ := by
          have := moment_pot (m := m) (n := n) h2 h1
          rw [show x - r - (x - 2 * r) = r by ring] at this
          exact this
  have Ig : ∫⁻ ω, g ω ^ (2 : ℝ) ∂P = ENNReal.ofReal (Real.exp
      (pot (m + 1) (n + 1) (x - r) - pot (m + 1) (n + 1) x)) := by
    have := moment_pot (m := m) (n := n) h0 h1
    rw [show x - r - x = -r by ring] at this
    rw [← this]
    refine lintegral_congr fun ω => ?_
    simp only [g]
    rw [← neg_div, sq]
  calc P A ^ 2 ≤ ((∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left cs 2
    _ = (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) * ∫⁻ ω, g ω ^ (2 : ℝ) ∂P := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := mul_le_mul' If Ig.le
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

end TetrominoDeposition.Goe.GeoTail
