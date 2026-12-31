/-
Le Chen. T4 of the short route, fourth part: the upper tail of the passage, for every length
and every reachable end, from the exact exponential moment and the shape.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Growth
public import TetrominoDeposition.Goe.GeoTail.Shape
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

open Geo

/-- The law of the weights, by its masses. -/
lemma geometric_eq_geo : geometricMeasure half = geo (1 / 2) := by
  have h0 : half ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [half] at this
  refine Measure.ext_of_singleton fun k => ?_
  rw [geometricMeasure_singleton h0, geo_singleton]
  congr 1
  simp only [half]
  ring

/-- Independent coordinates of one geometric law have the product law. -/
lemma map_eq_pi {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : κ → Ω → ℕ} {s : ℝ} (ind : iIndepFun Y P)
    (law : ∀ k, HasLaw (Y k) (geo s) P) :
    P.map (fun ω k => Y k ω) = Measure.pi fun _ => geo s := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k => (law k).aemeasurable).1 ind]
  congr 1
  funext k
  exact (law k).map_eq

variable {m n : ℕ}

/-- The growth on a rectangle of cells. -/
def boxGrow (c : Fin (m + 1) × Fin (n + 1) → ℕ) : ℕ :=
  grow (fun p q => c (Fin.ofNat (m + 1) p, Fin.ofNat (n + 1) q)) (m + 1) (n + 1)

/-- The weights in the rectangle from (i, l). -/
def boxOf (w : Weights) (i l : ℤ) (s : Fin (m + 1) × Fin (n + 1)) : ℕ :=
  w (i + (s.1 : ℕ), l + ((s.1 : ℕ) + (s.2 : ℕ) : ℕ))

lemma passage_box (w : Weights) (i l : ℤ) :
    passage w i l (m + n) (i + m) + w (i, l) = boxGrow (m := m) (n := n) (boxOf w i l) := by
  rw [passage_grow w i l (m + n) m n rfl, boxGrow]
  refine grow_congr (m := m) (n := n) (fun p q hp hq => ?_) _ _ le_rfl le_rfl
  simp [seen, boxOf, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq)]

/-- The rectangle of fair weights has the product law. -/
lemma box_law {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (i l : ℤ) :
    μ.map (fun τ => boxOf (m := m) (n := n) (w τ) i l) = Measure.pi fun _ => geo (1 / 2) := by
  let g : Fin (m + 1) × Fin (n + 1) → ℤ × ℤ :=
    fun s => (i + (s.1 : ℕ), l + ((s.1 : ℕ) + (s.2 : ℕ) : ℕ))
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    push_cast at h2
    have h3 : (a : ℕ) = c := by omega
    have h4 : (b : ℕ) = d := by omega
    exact Prod.ext (Fin.ext h3) (Fin.ext h4)
  exact map_eq_pi (Y := fun s τ => w τ (g s)) (hw.independent.precomp inj)
    fun s => geometric_eq_geo ▸ hw.law (g s)

/-- The cells of the model with boundary have the same law. -/
lemma cells_law {a b s : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (b0 : 0 ≤ b) (b1 : b < 1) (s0 : 0 ≤ s)
    (s1 : s < 1) : (model m n a b s).map (fun x c => x (.inr (.inr c))) =
      Measure.pi fun _ => geo s := by
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b s l)) := by
    rcases l with l | l | l
    exacts [geo_prob a0 a1, geo_prob b0 b1, geo_prob s0 s1]
  have : IsProbabilityMeasure (model m n a b s) := by unfold model; infer_instance
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l) (model m n a b s) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact map_eq_pi (Y := fun c (x : Slot m n → ℕ) => x (.inr (.inr c)))
    (ind.precomp (Sum.inr_injective.comp Sum.inr_injective)) fun c =>
      (measurePreserving_eval (fun l => geo (ratio a b s l)) (.inr (.inr c))).hasLaw

/-- **The passage is dominated by the stationary height**, in law. -/
theorem passage_le_height {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (i l : ℤ) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a < 1)
    (b0 : 0 ≤ b) (b1 : b < 1) (X : ℝ) :
    μ {τ | X ≤ passage (w τ) i l (m + n) (i + m)} ≤
      model m n a b (1 / 2) {x | X ≤ height x (m + 1) (n + 1)} := by
  have mw : Measurable fun τ => boxOf (m := m) (n := n) (w τ) i l :=
    measurable_pi_iff.2 fun s => (measurable_pi_apply _).comp hw.measurable
  have mc : Measurable fun (x : Slot m n → ℕ) (c : Fin (m + 1) × Fin (n + 1)) =>
      x (.inr (.inr c)) := measurable_of_countable _
  set A : Set (Fin (m + 1) × Fin (n + 1) → ℕ) := {c | X ≤ boxGrow (m := m) (n := n) c}
  have mA : MeasurableSet A := (to_countable A).measurableSet
  calc μ {τ | X ≤ passage (w τ) i l (m + n) (i + m)}
      ≤ μ ((fun τ => boxOf (m := m) (n := n) (w τ) i l) ⁻¹' A) := by
        refine measure_mono fun τ (h : X ≤ _) => ?_
        change X ≤ ((boxGrow (m := m) (n := n) (boxOf (w τ) i l) : ℕ) : ℝ)
        rw [← passage_box]
        push_cast
        have : (0 : ℝ) ≤ w τ (i, l) := Nat.cast_nonneg _
        linarith
    _ = model m n a b (1 / 2) ((fun x c => x (.inr (.inr c))) ⁻¹' A) := by
        rw [← Measure.map_apply mw mA, box_law hw, ← Measure.map_apply mc mA,
          cells_law a0 a1 b0 b1 (by norm_num) (by norm_num)]
    _ ≤ _ := by
        refine measure_mono fun x (h : X ≤ _) => h.trans ?_
        exact Nat.cast_le.2 (grow_le_height x _ (fun p q _ _ => rfl) _ _ le_rfl le_rfl)

/-- **The upper tail**, for every length and every reachable end. -/
theorem upper_tail {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (i l : ℤ) (hL : 1 ≤ m + n) (u : ℝ) :
    μ {τ | 2 * ((m + n : ℕ) : ℝ) + m - (3 * m - ((m + n : ℕ) : ℝ)) ^ 2 / (1000 * ((m + n : ℕ) : ℝ))
        + (14 + 20 * u) * ((m + n : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ passage (w τ) i l (m + n) (i + m)} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  set L : ℝ := ((m + n : ℕ) : ℝ) with hLd
  have L1 : 1 ≤ L := by rw [hLd]; exact_mod_cast hL
  have Ls : L = m + n := by rw [hLd]; push_cast; ring
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨x, x0, x1, hx⟩ := interval_exists (d := m) L1 m0 (by linarith)
  set q := L ^ (1 / 3 : ℝ)
  have q0 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  set r := 1 / (20 * q) with hr
  have r0 : 0 < r := by positivity
  have rq : r * (20 * u * q) = u := by rw [hr]; field_simp
  set M := 2 * L + m - (3 * m - L) ^ 2 / (1000 * L) + 14 * q with hM
  set X := 2 * L + m - (3 * m - L) ^ 2 / (1000 * L) + (14 + 20 * u) * q with hX
  obtain ⟨c1, c2⟩ := ratio_near (x := x) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨e1, e2⟩ := ratio_near (x := x + r) (abs_le.2 ⟨by linarith, by linarith⟩)
  set a := 3 / 4 * Real.exp (-x) with ha
  set a' := 3 / 4 * Real.exp (-(x + r)) with ha'
  set b := 2 / 3 * Real.exp x with hb
  have a0 : 0 < a := by positivity
  have a0' : 0 < a' := by positivity
  have b0 : 0 < b := by positivity
  have ab : a * b = 1 / 2 := by
    rw [ha, hb, show 3 / 4 * Real.exp (-x) * (2 / 3 * Real.exp x) =
      1 / 2 * (Real.exp (-x) * Real.exp x) by ring, ← Real.exp_add]
    simp
  have at' : a' * Real.exp r = a := by
    rw [ha, ha', mul_assoc, ← Real.exp_add]; congr 2; ring
  have bt : b * Real.exp r = 2 / 3 * Real.exp (x + r) := by
    rw [hb, mul_assoc, ← Real.exp_add]
  have mom := height_moment (m := m) (n := n) (t := Real.exp r) a0 (by linarith) b0 (by linarith)
    a0' (by linarith) (Real.exp_pos r) at' (by rw [bt]; linarith)
  rw [ab, bt] at mom
  have val : ((1 - a') / (1 - a)) ^ (m + 1) *
      ((1 - b) / (1 - 2 / 3 * Real.exp (x + r))) ^ (n + 1) =
      Real.exp (pot (m + 1) (L - m + 1) (x + r) - pot (m + 1) (L - m + 1) x) := by
    have p1 : (0 : ℝ) < (1 - a') / (1 - a) := div_pos (by linarith) (by linarith)
    have p2 : (0 : ℝ) < (1 - b) / (1 - 2 / 3 * Real.exp (x + r)) :=
      div_pos (by linarith) (by linarith)
    rw [← Real.exp_log p1, ← Real.exp_log p2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_add, Real.log_div (by linarith) (by linarith),
      Real.log_div (by linarith) (by linarith), pot, pot, Ls]
    congr 1
    push_cast
    ring
  rw [val] at mom
  refine (passage_le_height hw i l a0'.le (by linarith) b0.le (by linarith) X).trans ?_
  have pw (k : ℕ) (h : X ≤ k) : Real.exp (r * X) ≤ Real.exp r ^ k := by
    rw [← Real.exp_natCast_mul, mul_comm (k : ℝ)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h r0.le)
  have mk := mul_meas_ge_le_lintegral (μ := model m n a' b (1 / 2))
    (f := fun x => ENNReal.ofReal (Real.exp r ^ height x (m + 1) (n + 1)))
    (measurable_of_countable _) (ENNReal.ofReal (Real.exp (r * X)))
  rw [mom] at mk
  have sub : model m n a' b (1 / 2) {x | X ≤ height x (m + 1) (n + 1)} ≤
      model m n a' b (1 / 2) {x | ENNReal.ofReal (Real.exp (r * X)) ≤
        ENNReal.ofReal (Real.exp r ^ height x (m + 1) (n + 1))} :=
    measure_mono fun x h => ENNReal.ofReal_le_ofReal (pw _ h)
  refine sub.trans ?_
  have E0 : ENNReal.ofReal (Real.exp (r * X)) ≠ 0 := by simpa using Real.exp_pos _
  refine (ENNReal.mul_le_mul_iff_right E0 ENNReal.ofReal_ne_top).1 (mk.trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hx.trans ?_))
  have : r * X = r * M + u := by rw [← rq, hX, hM]; ring_nf
  linarith

end TetrominoDeposition.Goe.GeoTail
