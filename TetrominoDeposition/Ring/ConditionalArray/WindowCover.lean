/-
Le Chen. Testing one duration at or above the first scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.CoverRisk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- A uniform window estimate for t₀ ≤ duration ≤ T. -/
lemma cover_long (ha : 0 < (α:ℝ)) (hm : MarkedClocks α P N M)
    (hv : v = Cell.velocity P N (Cell.marks ∘ M) 0) (hpen : fullPenalty P N M v B t₀ F c)
    (h : joinThree P N M L B v K p) (hr : firstRatios B t₀ a R) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hF : 0 < F) (hL : 3 ≤ L) (hT : t₀ ≤ T) (hA : (B T)^2 = (L:ℝ))
    (hst : s ≤ t) (hs : t₀ ≤ (t:ℝ)-s) (ht : (t:ℝ)-s ≤ T) (hD : 1 ≤ D)
    (hvb : v ≤ D * B t₀) (hlog : Real.log 16 ≤ r) {J : ℕ}
    (hJ : ∀ j : ℕ, J ≤ j → ∃ u : ℝ, 1 ≤ u ∧ t₀ ≤ 2^j ∧
      K*u^p ≤ 2^j ∧ 32*K*R*u^p ≤ ((2:ℝ)^j)^a ∧
      4^j * Real.exp (-u) ≤ Real.exp (-(r*j)) ∧
      Real.exp (-(c*4^j)) ≤ Real.exp (-(r*j))) (hj : J ≤ j) :
    P.real {ω | ¬ whole (sliceWord L (N ω) (M ω) s t)
      (v*((t:ℝ)-s)) (D*B T*4^j)} ≤ 96*(6*K+F) * Real.exp (-(r*j)) := by
  have hb := hr.2.2.2.1 _ hs
  have hm' := hr.2.2.2.2.1 hs hT ht
  have hw := (pow_le_pow_left₀ hb.le hm' 2).trans_eq hA
  have hv' := hvb.trans (mul_le_mul_of_nonneg_left
    (hr.2.2.2.2.1 le_rfl hs hs) (zero_le_one.trans hD))
  refine cover_risk hb hm' hA hD (by positivity) hlog ?_ hj
  intro i hi z
  obtain ⟨y,hy,h₀,hk,hg,hl,he⟩ := hJ i hi
  exact interval_tail ha hm hv hpen h.one hr hK hp hF hL hst hs hw hD hv' z hy h₀ hk hg hl he

end TetrominoDeposition.Ring.Passages
