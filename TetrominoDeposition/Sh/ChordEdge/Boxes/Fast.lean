/-
Le Chen. P:sh-chord B1. The long tilt and the common list event. Keep travel for the box
estimate. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Tilt

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

variable {x q : ℕ → ℤ}

def fast (r v M L C ε : ℝ) (k : ℕ) (x q : ℕ → ℤ) :=
  -2 * ε * k ≤ (∑ j ∈ Finset.range k, gain v M r q j) ∧
  (∑ j ∈ Finset.range k, |disp r x j - 1|) ≤ (C + 3) * k / L

lemma fast_of_lists (hl : 0 < L) (he : ε ≤ 1)
    (ht : -ε * k ≤ ∑ j ∈ Finset.range k, (gain v M r q j + L * (disp r x j - 1)))
    (ha : (∑ j ∈ Finset.range k, max (gain v M r q j) 0) ≤ C * k)
    (hb : (∑ j ∈ Finset.range k, max (|disp r x j| - 1) 0) ≤ ε / L * k) :
    fast r v M L C ε k x q := by
  have hz : L * ∑ j ∈ Finset.range k, max (disp r x j - 1) 0 ≤ ε * k := by
    rw [div_mul_eq_mul_div] at hb
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      max_le_max (sub_le_sub (le_abs_self (disp r x j)) (le_refl (1:ℝ))) le_rfl) hl.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hl).mp hb
  rw [neg_mul] at ht
  obtain ⟨h,_,h'⟩ := Edge.path_bounds (z:=fun j => disp r x j - 1) hl he ht ha hz
  exact ⟨by rw [neg_mul,neg_mul]; exact h,h'⟩

omit [IsProbabilityMeasure μ] in
theorem fast_travel (hl : ListBounds μ P N B (chordSpeed μ P N B 0) D C)
    (ht : TiltTest μ P N B (chordSpeed μ P N B)) (hs : IsChordSlope (chordSpeed μ P N B) 1)
    (hL : 1 < L) (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ᶠ k : ℕ in atTop,
      let v := chordSpeed μ P N B 0
      let M := scale μ P N B v T r
      AtLeast P (3/4) fun ω => ∃ x q, Chain (N ω) (B ω) (chordTime μ r) k x q ∧
        travel r k x ≤ D * k ∧ fast r v M L C ε k x q := by
  have hp := zero_lt_one.trans hL
  filter_upwards [hl (ε/L) (div_pos he hp),eventually_ge_atTop 1] with r hr h1
  intro T hT
  filter_upwards [ht 1 hs r T L h1 hT ε (1/8) he (by norm_num),eventually_ge_atTop 1]
    with k hk h2
  refine (hk.both (hr T hT k h2) (c:=3/4) (by norm_num)).weaken le_rfl ?_
  rintro ω ⟨⟨x,q,hx,hq⟩,hw⟩
  obtain ⟨ha,hb,hc⟩ := hw x q hx
  exact ⟨x,q,hx,ha,fast_of_lists hp he1.le hq hb hc⟩

omit [IsProbabilityMeasure μ] in
theorem fast_paths (hl : ListBounds μ P N B (chordSpeed μ P N B 0) D C)
    (ht : TiltTest μ P N B (chordSpeed μ P N B)) (hs : IsChordSlope (chordSpeed μ P N B) 1) :
    FastPaths μ P N B (chordSpeed μ P N B 0) C := by
  intro L ε hL he he1
  filter_upwards [fast_travel hl ht hs hL he he1] with r hr
  intro T hT
  filter_upwards [hr T hT] with k hk
  refine hk.weaken le_rfl ?_
  rintro ω ⟨x,q,hx,_,ha⟩
  exact ⟨x,q,hx,ha⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
