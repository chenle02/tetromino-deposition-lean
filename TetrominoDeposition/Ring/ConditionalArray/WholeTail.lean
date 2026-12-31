/-
Le Chen. A common tail estimate for all deterministic windows through T. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.WindowCover
public import TetrominoDeposition.Ring.ConditionalArray.ShortWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- The event controls all lifts between 0 and 2L. The test level
and constants precede the marked clock space. -/
lemma whole_tail.{u} (ha : 0 < (α:ℝ)) (hr : firstRatios B t₀ a R)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hF : 0 < F) (hc : 0 < c) (hlog : Real.log 16 ≤ r) :
    ∃ (D G : ℝ) (J : ℕ), 0 < D ∧ 0 < G ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        fullPenalty P N M v B t₀ F c →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → joinThree P N M L B v K p →
        ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) → ∀ s t : Time, s ≤ t → (t:ℝ)-s ≤ T →
        ∀ j : ℕ, J ≤ j →
          P.real {ω | ¬ whole (sliceWord L (N ω) (M ω) s t)
            (v*((t:ℝ)-s)) (D*B T*4^j)} ≤ G * Real.exp (-(r*j)) := by
  obtain ⟨J,hJ⟩ := rates (r:=r) hK hp hr.2.2.1 hr.2.1 hc t₀
  let D := max 1 (96 * Real.exp 1 * t₀ / B t₀)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨2*D,96*(6*K+F),J,by positivity,by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen L _ hL hj T hT hA s t hst ht j hj'
  have hb := hr.2.2.2.1 t₀ le_rfl
  have hspeed := Cell.speed_bounds (Cell.cell_inputs hm) .output 0
  have hv : 0 ≤ v := zero_le_one.trans hspeed.1
  have hv' : v ≤ 96 * Real.exp 1 :=
    hspeed.2.trans_eq (by rw [abs_zero,add_zero,mul_one])
  have hv₀ : v*t₀ ≤ D*B t₀ := (mul_le_mul_of_nonneg_right hv' (zero_le_one.trans hr.1)).trans
    ((div_le_iff₀ hb).mp (le_max_right _ _))
  have hvb := (le_mul_of_one_le_right hv hr.1).trans hv₀
  have he : v*t₀ ≤ D * B T * 4^j := by
    have hbT := hr.2.2.2.1 T hT
    exact (hv₀.trans (mul_le_mul_of_nonneg_left (hr.2.2.2.2.1 le_rfl hT hT)
      (zero_le_one.trans hD))).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num)))
  rw [mul_assoc 2 D (B T),mul_assoc 2 (D*B T)]
  rcases le_total t₀ ((t:ℝ)-s) with hs|hs
  · refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
      (cover_long ha hm rfl hpen hj hr hK hp hF hL hT hA hst hs ht hD hvb hlog hJ hj')
    intro ω bad good
    exact bad (whole.raise good (le_mul_of_one_le_left
      ((mul_nonneg hv (zero_le_one.trans hr.1)).trans he) one_le_two))
  · let u : Time := ⟨(s:ℝ) + t₀, add_nonneg s.coe_nonneg (zero_le_one.trans hr.1)⟩
    have hu : (u:ℝ)-s = t₀ := add_sub_cancel_left _ _
    refine short_risk hm hL hst hs hv he u hu ?_
    have hlong := cover_long ha hm rfl hpen hj hr hK hp hF hL hT hA
      (show s ≤ u from NNReal.coe_le_coe.mp (le_add_of_nonneg_right (zero_le_one.trans hr.1))) hu.ge (hu.le.trans hT) hD hvb hlog hJ hj'
    rwa [hu] at hlong

end TetrominoDeposition.Ring.Passages
