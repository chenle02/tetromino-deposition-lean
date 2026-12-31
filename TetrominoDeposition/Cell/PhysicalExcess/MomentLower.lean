/-
Le Chen. Lower tail of the tilted score from a flat winner. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.MomentCut

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Endgame

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}
  {t : Time} {v h B K z : ℝ}

/-- On the complement of the two flat errors, test a flat winner at tilt h. -/
lemma flat_guard {ω : Ω} (hn : good (N ω)) (hh : 0 < h) (hb : 0 < B)
    (hp : 1 ≤ h*B) (hK : 2 ≤ K) (hz : 1 ≤ z)
    (hval : |height (N ω) (M ω) t 0 0 - (t:ℝ)*v| ≤ z*B)
    (hstart : ¬missed .start 0 (z*B^2) (N ω) (M ω) t 0) :
    -(z*K) ≤ tilted N M v h B t 0 ω := by
  obtain ⟨p,hr,he⟩ := FixedTails.flat_attain hn (M ω) t 0
  have hd : |(p.2.1:ℝ) - (0:ℤ)| ≤ z*B^2 := by
    by_contra hbad
    exact hstart ⟨p,hr,show (0:ℝ) + (p.2.2:ℝ) = _ by rw [zero_add,he],hbad⟩
  have hw := FixedTails.route_le hn hr h
  rw [he] at hw
  have hz' := zero_le_one.trans hz
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hh.le
  have h₂ := mul_le_mul_of_nonneg_left hp (mul_nonneg hz' hb.le)
  have h₃ := mul_le_mul_of_nonneg_left hK (show 0 ≤ z*(h*B^2) by positivity)
  unfold tilted scoreFromZero
  apply (le_div_iff₀ (by positivity : 0 < h*B^2)).mpr
  change -(z*K) * (h*B^2) ≤
    lineScore (N ω) (marks (M ω)) 0 (initialWindow t) .output h - (t:ℝ)*v
  linarith only [hw,(abs_le.mp hval).1,h₁,h₂,h₃]

lemma tilt_lower_tail [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} (hm : MarkedClocks α P N M)
    (hh : 0 < h) (hb : 0 < B) (hp : 1 ≤ h*B) (hK : 2 ≤ K) (hz : 1 ≤ z) :
    P.real {ω | tilted N M v h B t 0 ω < -(z*K)} ≤
      flatRisk P N M v t 0 (z*B) (z*B^2) := by
  unfold flatRisk
  refine (real_event_le ?_).trans (measureReal_union_le _ _)
  filter_upwards [search_event hm.1] with ω hw hω
  by_cases h₁ : z*B < |height (N ω) (M ω) t 0 0 - (t:ℝ)*v|
  · exact .inl h₁
  refine .inr ?_
  by_contra h₂
  exact (not_lt_of_ge (flat_guard (N := N) (M := M) (ω := ω) hw.1 hh hb hp hK hz
    (le_of_not_gt h₁) h₂)) hω

end TetrominoDeposition.Cell.PhysicalExcess
