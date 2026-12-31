/-
Le Chen. ConeModulus, sixth part: from the weights to the model with boundary, the means of
the edges near the parameter zero, and a bound for very large deviations.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Upper
public import TetrominoDeposition.Goe.GeoTail.Walk
public import TetrominoDeposition.Goe.GeoTail.Exit
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

open Geo

variable {m n : ℕ}

/-- The cells of a box, as a function of two indices. -/
def boxCells (c : Fin (m + 1) × Fin (n + 1) → ℕ) (p q : ℕ) : ℕ :=
  c (Fin.ofNat (m + 1) p, Fin.ofNat (n + 1) q)

/-- **Transfer.** An event on the cells has the same probability for the fair weights and for
every model with boundary. -/
theorem transfer {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (i l : ℤ) {a c : ℝ} (ha : 0 < a ∧ a < 1)
    (hc : 0 < c ∧ c < 1) (E : Set (ℕ → ℕ → ℕ)) :
    μ {τ | boxCells (m := m) (n := n) (boxOf (w τ) i l) ∈ E} =
      model m n a c (1 / 2) {x | cellsOf x ∈ E} := by
  let E' : Set (Fin (m + 1) × Fin (n + 1) → ℕ) := {c | boxCells c ∈ E}
  have mE : MeasurableSet E' := E'.to_countable.measurableSet
  have mb : Measurable fun τ => boxOf (m := m) (n := n) (w τ) i l :=
    Measurable.of_eval fun s => (measurable_pi_apply _).comp hw.measurable
  have mc : Measurable fun (x : Slot m n → ℕ) (c : Fin (m + 1) × Fin (n + 1)) =>
    x (.inr (.inr c)) := measurable_of_countable _
  have e₁ := Measure.map_apply (μ := μ) mb mE
  have e₂ := Measure.map_apply (μ := model m n a c (1 / 2)) mc mE
  rw [box_law hw] at e₁
  rw [cells_law ha.1.le ha.2 hc.1.le hc.2 (by norm_num) (by norm_num)] at e₂
  exact e₁.symm.trans e₂

/-- The passages in the box are growths of its cells. -/
lemma passage_cells (w : Weights) (i l : ℤ) {L p q : ℕ} (h : p + q = L) (hp : p ≤ m)
    (hq : q ≤ n) : passage w i l L (i + p) + w (i, l) =
      grow (boxCells (m := m) (n := n) (boxOf w i l)) (p + 1) (q + 1) := by
  rw [passage_grow w i l L p q h]
  refine grow_congr (m := m) (n := n) (fun p q hp hq => ?_) _ _ (by omega) (by omega)
  simp [seen, boxCells, boxOf, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq)]

/-- **The means.** At the parameter x the mean gain of a cell differs from one by at most 55 |x|. -/
lemma mean_near {x : ℝ} (h : |x| ≤ 1 / 10) :
    |mean (labelRatio x) - mean (keepRatio x) - 1| ≤ 55 * |x| := by
  have r := ratio_near h
  have e₁ := (exp_near (x := -x) (by rwa [abs_neg])).2
  have e₂ := (exp_near h).2
  rw [abs_neg] at e₁
  have a : mean (labelRatio x) - 3 = 3 * (Real.exp (-x) - 1) / (1 - 3 / 4 * Real.exp (-x)) := by
    have ne : 1 - 3 / 4 * Real.exp (-x) ≠ 0 := by linarith
    rw [mean, labelRatio, eq_div_iff ne, sub_mul, div_mul_cancel₀ _ ne]; ring
  have c : mean (keepRatio x) - 2 = 2 * (Real.exp x - 1) / (1 - 2 / 3 * Real.exp x) := by
    have ne : 1 - 2 / 3 * Real.exp x ≠ 0 := by linarith
    rw [mean, keepRatio, eq_div_iff ne, sub_mul, div_mul_cancel₀ _ ne]; ring
  have a' : |mean (labelRatio x) - 3| ≤ 33 * |x| := by
    rw [a, abs_div, abs_of_pos (by linarith : 0 < 1 - 3 / 4 * Real.exp (-x)),
      div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg x, r.1]
  have c' : |mean (keepRatio x) - 2| ≤ 22 * |x| := by
    rw [c, abs_div, abs_of_pos (by linarith : 0 < 1 - 2 / 3 * Real.exp x),
      div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg x, r.2]
  have a' := abs_le.1 a'
  have c' := abs_le.1 c'
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma ratios_le {x : ℝ} (h : |x| ≤ 1 / 10) : labelRatio x ≤ 9 / 10 ∧ keepRatio x ≤ 9 / 10 := by
  have r := ratio_near h
  unfold labelRatio keepRatio
  exact ⟨by linarith, by linarith⟩

/-- **Very large deviations** of the growth of the full box. -/
theorem box_tail (u : ℝ) : model m n (labelRatio (1 / 20)) (keepRatio 0) (1 / 2)
    {x | 5 * ((m : ℝ) + 1 + (n + 1)) + 20 * u ≤ grow (cellsOf x) (m + 1) (n + 1)} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  set N : ℝ := (m : ℝ) + 1 + (n + 1) with hN
  have mom := moment_pot (m := m) (n := n) (x := 0) (y := 1 / 20) (by norm_num)
    (by rw [abs_of_pos] <;> norm_num)
  have pl := pot_le (m := (m : ℝ) + 1) (n := (n : ℝ) + 1) (x := 0) (y := 1 / 20) (M := 5 * N)
    (by norm_num) (by norm_num) (by norm_num) fun z hz => by
      have hz' : |z| ≤ 1 / 10 := by rw [abs_of_nonneg hz.1]; linarith [hz.2]
      refine (slope_le (by positivity) (by positivity) hz').trans ?_
      have z2 : z ^ 2 ≤ 1 / 400 := by nlinarith [hz.1, hz.2]
      have q := mul_le_mul_of_nonneg_left z2 (by positivity : 0 ≤ 500 * N)
      have hm : 0 ≤ ((m : ℝ) + 1) * z := mul_nonneg (by positivity) hz.1
      have hn := mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ (n : ℝ) + 1)
      have hmn : 0 ≤ (m : ℝ) := by positivity
      have hnn : 0 ≤ (n : ℝ) := by positivity
      rw [show 500 * ((m : ℝ) + 1 + (n + 1)) = 500 * N by rw [hN]]
      rw [hN] at q ⊢
      nlinarith
  let f : (Slot m n → ℕ) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (Real.exp ((1 / 20 - 0) * height ω (m + 1) (n + 1)))
  have mk := mul_meas_ge_le_lintegral₀ (μ := mixedModel m n (1 / 20) 0) (f := f)
    (measurable_of_countable _).aemeasurable (ENNReal.ofReal (Real.exp (N / 4 + u)))
  have sub : {x : Slot m n → ℕ | 5 * N + 20 * u ≤ grow (cellsOf x) (m + 1) (n + 1)} ⊆
      {x | ENNReal.ofReal (Real.exp (N / 4 + u)) ≤ f x} := by
    intro x hx
    have hx : 5 * N + 20 * u ≤ grow (cellsOf x) (m + 1) (n + 1) := hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have g : (grow (cellsOf x) (m + 1) (n + 1) : ℝ) ≤ height x (m + 1) (n + 1) := by
      exact_mod_cast grow_le_height x (cellsOf x) (fun _ _ _ _ => rfl) _ _ le_rfl le_rfl
    linarith
  have mk := mk.trans (mom.le.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (pl.trans (le_of_eq (by ring : (1 / 20 - 0) * (5 * N) = N / 4))))))
  refine (measure_mono sub).trans ?_
  change mixedModel m n (1 / 20) 0 _ ≤ _
  have pos : 0 < Real.exp (N / 4 + u) := Real.exp_pos _
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 pos).ne')
    (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos pos, ← Real.exp_sub] at mk
  refine mk.trans (le_of_eq ?_)
  congr 2; ring

end TetrominoDeposition.Goe.GeoTail
