/-
Le Chen. P:sh-chord A3, Chapter 20. Apply the usable envelope once at the full length j s, at
tilt o+b. Adapted from Cell/LowerEnvelope and LowerBudget.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Long

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {j : ℕ} {f : Finset ℝ}

lemma whole_envelope_jar (hf : WindowData H v a b T R A r q L D h) (hp : 1 ≤ p) :
    envelope H v a b (p*L) (p*(A*h))/(p*(A*h)) ≤ 40000000/A*r⁻¹ := by
  have ho := hf.ord
  have hv := ho.valid
  have hh := (tp_pos hf.time _).trans_le hf.height
  have ha := zero_lt_one.trans_le ho.big
  have hr := zero_lt_one.trans_le hf.level
  have hp' := zero_lt_one.trans_le hp
  have h₀ := one_le_mul_of_one_le_of_one_le hp hf.duration
  have h₁ : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have h₂ := Slope.envelope_drop hv hf.convex hf.slope h₀
    (by positivity : 0 < p*(A*h)) (inv_pos.mpr hp') h₁
    (inv_mul_cancel_left₀ hp'.ne' (A*h)).le
  rw [inv_mul_cancel_left₀ hp'.ne'] at h₂
  have h₃ : p⁻¹ ≤ (p⁻¹)^((1:ℝ)/2+H.δ+H.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (inv_pos.mpr hp') h₁ hv.room
  have h₄ := (mul_le_mul_of_nonneg_right h₃
    (envelope_nonneg hv hf.slope (zero_lt_one.trans_le h₀) v _)).trans h₂
  have h₅ := (Slope.envelope_controlled hv hf.convex hf.slope hf.duration).growth h A hh ho.big
  have h₆ : A^H.ε ≤ 2 := by
    refine (Real.rpow_le_rpow ha.le ?_ hv.hε.le).trans ho.width
    exact ho.base_le.trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 6)))
  have h₇ := h₅.trans (mul_le_mul_of_nonneg_right h₆
    (envelope_nonneg hv hf.slope (zero_lt_one.trans_le hf.duration) v _))
  have hi := h₄.trans h₇
  have hu : envelope H v a b L h = h/r :=
    (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans hf.equation.symm)
  rw [hu,inv_mul_le_iff₀ hp'] at hi
  rw [div_le_iff₀ (by positivity)]
  exact hi.trans (by field_simp; linarith)

lemma lower_budget_jar (hf : WindowData H v a b T R A r q L D h) (hp : 1 ≤ p) :
    (envelope H v a b (p*L) (p*(A*h))/(p*(A*h)))^q ≤ stripBudget R r q := by
  have ho := hf.ord
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have hL := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hp' := zero_lt_one.trans_le hp
  have hu := envelope_nonneg ho.valid hf.slope (mul_pos hp' hL) v (p*(A*h))
  refine (Real.rpow_le_rpow (div_nonneg hu (by positivity)) (whole_envelope_jar hf hp)
    (by linarith only [ho.moment] : 0 ≤ q)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
  exact mul_le_mul_of_nonneg_right
    (ho.saving.trans (Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num))) (by positivity)

lemma lower_failure_jar (hf : WindowData H (centred (velocity P N M) o) a b T R A r q s D h)
    (hk : H.K ∈ markUsable P N M o H a q) (hj : 0 < j) :
    let v := velocity P N M
    P.real {ω | ¬lowerGrid (N ω) (M ω) v (o+b) h (4096*A) s j} ≤ stripBudget R r q := by
  intro v
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have ht : ((gridTime s j):ℝ) = (j:ℝ)*s := by simp [gridTime]
  have ht' : 1 ≤ ((gridTime s j):ℝ) := ht.symm ▸ one_le_mul_of_one_le_of_one_le hp hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le hf.ord.big
  have he : 0 < (j:ℝ)*(A*h) := by positivity
  have hu : P.real {ω | (j:ℝ)*(A*h) < |markError P N M o (gridTime s j) b 0 ω|} ≤
      (envelope H (centred v o) a b (gridTime s j) (j*(A*h))/(j*(A*h)))^q :=
    hk.2 _ ht' b hf.slope 0 _ he
  rw [ht] at hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hu.trans (lower_budget_jar hf hp))
  intro ω hω
  have h₁ := lt_of_not_ge (show ¬lowerGrid (N ω) (M ω) v (o+b) h (4096*A) s j from hω)
  change (j:ℝ)*(A*h) < |lineScore (N ω) (M ω) 0 (initialWindow (gridTime s j))
    .output (o+b)-((gridTime s j):ℝ)*v (o+b)|
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith only [h₁,he]

end TetrominoDeposition.Sh.Link.MarkRanges
