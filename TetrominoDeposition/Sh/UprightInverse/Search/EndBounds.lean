/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/EndBounds.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Bounds
public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyOne

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical
open Cell.PhysicalScaleRatio (exists_large_exp_bound)

universe u

/-- A single upper-tail event handles every earlier cut, including T.
The shift from b(T) to B costs a factor two in both the intercept and
the denominator of the displacement penalty. -/
lemma end_bounds {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {v t₀ B : ℝ} {b : ℝ → ℝ} {T : Time},
        TailBounds P N v b C c t₀ → t₀ ≤ (T:ℝ) → 0 < B → B ≤ b T → b T ≤ 2*B →
        P.real {ω | ¬ (-(M*B) ≤ run (3/4) (N ω) full 0 0 T 0 - (T:ℝ)*v ∧
          ∀ r : Time, r ≤ T → ∀ (x : ℤ) (q : ℝ), best (3/4) (N ω) full r T x 0 = ↑q →
            q - ((T:ℝ)-r)*v ≤ M*B - |(x:ℝ)|/(4*B))} ≤ 1/5 := by
  obtain ⟨z,hz,hsmall⟩ := exists_large_exp_bound (C := C) (τ := 1/10) (L := 1+C)
    hc (by norm_num)
  have hz₁ : 1 ≤ z := by linarith only [hz,hC]
  refine ⟨2*z,by linarith only [hz₁],?_⟩
  intro Ω _ P _ N v t₀ B b T ht hT hB hlo hhi
  have hb := hB.trans_le hlo
  have hcost : z * b T ≤ 2*z*B :=
    (mul_le_mul_of_nonneg_left hhi (zero_le_one.trans hz₁)).trans_eq (by ring)
  have hdiam : ∀ i ∈ ({0} : Set ℤ), ∀ j ∈ ({0} : Set ℤ), |(i:ℝ)-j| ≤ 2 * (b T)^2 := by
    intro i hi j hj
    rw [mem_singleton_iff] at hi hj
    rw [hi,hj,sub_self,abs_zero]
    positivity
  let L := {ω | z * b T < (T:ℝ)*v - run (3/4) (N ω) full 0 0 T 0}
  let U := {ω | inverseExcess (N ω) T {0} v (b T) z}
  have tails := ht T hT z hz₁
  have hL : P.real L ≤ 1/10 := tails.2.trans hsmall
  have hU : P.real U ≤ 1/10 := (tails.1 {0} hdiam).trans hsmall
  refine (measureReal_mono ?_).trans ((measureReal_union_le (μ := P) L U).trans
    (by linarith only [hL,hU]))
  intro ω hbad
  by_contra hgood
  apply hbad
  have hlow : (T:ℝ)*v - run (3/4) (N ω) full 0 0 T 0 ≤ z * b T :=
    le_of_not_gt fun h => hgood (Or.inl h)
  refine ⟨by linarith only [hlow,hcost],?_⟩
  intro r hr x q hq
  have hupper : q - ((T:ℝ)-r)*v + |(x:ℝ)|/(2 * b T) ≤ z * b T := by
    apply le_of_not_gt
    intro h
    apply hgood
    right
    refine ⟨r,hr,0,mem_singleton 0,x,q,hq,?_⟩
    rwa [Int.cast_zero,sub_zero]
  have hp : |(x:ℝ)|/(4*B) ≤ |(x:ℝ)|/(2 * b T) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith only [hhi])
  linarith only [hp,hupper,hcost]

end TetrominoDeposition.Sh.Upright.Inverse.Search
