/-
Le Chen. The phase of the current at one frequency. L is the mean of the normalized wave of
B(a+d-l) - B(a) - J, with J the window current at a. Stationarity of the output over the two
cells [a,a+d] and [a+d,a+2d] gives L' = i h p² L up to every power of t, hence L = exp(i h
p³/3). Only one frequency at a time is used, and no translation of space. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Mean
import TetrominoDeposition.Goe.Jump.Extrapolate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- A kernel and an input. -/
abbrev Pt := (ℝ → ℝ → ℝ) × (ℝ → ℝ)

/-- The mean of a functional of the kernel and the input. -/
def avg (P : Measure Ω) (Q : Measure S) (k : Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (f : Pt → ℂ) : ℂ :=
  ∫ p : Ω × S, f (k p.1, B p.2) ∂P.prod Q

/-- The current at y from the window around y. -/
def wcur (t y : ℝ) (q : Pt) : ℝ := current q.1 (Icc (y - half t) (y + half t)) q.2 y

/-- The part of the output increment that is read left of a+d-l. -/
def lft (t a : ℝ) (q : Pt) : ℝ := q.2 (a + t ^ 76 - half t) - q.2 a - wcur t a q

/-- The part of the output increment that is read right of y-l. -/
def rgt (t y : ℝ) (q : Pt) : ℝ := q.2 y - q.2 (y - half t) + wcur t y q

/-- The phase. -/
def phase (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (t p a : ℝ) : ℂ :=
  avg P Q (K (t ^ 120)) B fun q => wave (t ^ 76 - half t) p (lft t a q)

lemma wcur_meas (t y : ℝ) : Measurable (wcur t y) := window_measurable _ _

lemma lft_meas (t a : ℝ) : Measurable (lft t a) :=
  ((value_meas _).sub (value_meas _)).sub (wcur_meas t a)

lemma rgt_meas (t y : ℝ) : Measurable (rgt t y) :=
  ((value_meas _).sub (value_meas _)).add (wcur_meas t y)

lemma wcur_local {t : ℝ} (ht : t ∈ Small) {y u v : ℝ} (hu : u ≤ y - half t)
    (hv : y + half t ≤ v) : Local u v (wcur t y) := by
  have := half_pos ht
  exact current_local (by linarith) ⟨by linarith, by linarith⟩ hu hv

lemma half_eq (t : ℝ) : t ^ 76 = 4 * half t := by unfold half; ring

lemma lft_local {t : ℝ} (ht : t ∈ Small) (a : ℝ) :
    Local (a - half t) (a + t ^ 76 - half t) (lft t a) := by
  have h := half_pos ht
  have e := half_eq t
  exact (increment_local (x := a) (y := a + t ^ 76 - half t) ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩).comp₂ (wcur_local ht le_rfl (by linarith)) fun x y => x - y

lemma rgt_local {t : ℝ} (ht : t ∈ Small) {y v : ℝ} (hv : y + half t ≤ v) :
    Local (y - half t) v (rgt t y) := by
  have h := half_pos ht
  exact (increment_local (x := y - half t) (y := y) ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩).comp₂ (wcur_local ht le_rfl hv) fun x y => x + y

lemma Local.map {E F : Type*} {u v : ℝ} {f : Pt → E} (hf : Local u v f) (φ : E → F) :
    Local u v fun q => φ (f q) := fun k H hk hH => congrArg φ (hf k H hk hH)

/-! ### Products over three and two blocks -/

section Products

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Type} [MeasurableSpace T]
  {U : Measure T} [IsProbabilityMeasure U] {k : Ω → ℝ → ℝ → ℝ}

theorem product_three (hB : TwoSidedMotion Q B) (ck : ∀ ω, Continuous (uncurry (k ω)))
    {copy : Fin 3 → T → ℝ → ℝ → ℝ} (cc : ∀ i τ, Continuous (uncurry (copy i τ)))
    (law : ∀ i, IdentDistrib (copy i) k U P) (ind : iIndepFun copy U) {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : x₀ ≤ x₁) (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃) {f g l : Pt → ℂ} (mf : Measurable f)
    (mg : Measurable g) (ml : Measurable l) (lf : Local x₀ x₁ f) (lg : Local x₁ x₂ g)
    (ll : Local x₂ x₃ l) :
    ∫ p : T × S, f (copy 0 p.1, B p.2) * g (copy 1 p.1, B p.2) * l (copy 2 p.1, B p.2)
      ∂U.prod Q = avg P Q k B f * avg P Q k B g * avg P Q k B l := by
  have := product_integral hB cc ck law ind (u := ![x₀, x₁, x₂]) (v := ![x₁, x₂, x₃])
    (F := ![f, g, l]) (by intro i; fin_cases i <;> simpa) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa)
  simpa [Fin.prod_univ_three, avg] using this

theorem product_two (hB : TwoSidedMotion Q B) (ck : ∀ ω, Continuous (uncurry (k ω)))
    {copy : Fin 2 → T → ℝ → ℝ → ℝ} (cc : ∀ i τ, Continuous (uncurry (copy i τ)))
    (law : ∀ i, IdentDistrib (copy i) k U P) (ind : iIndepFun copy U) {x₀ x₁ x₂ : ℝ}
    (h₀ : x₀ ≤ x₁) (h₁ : x₁ ≤ x₂) {f g : Pt → ℂ} (mf : Measurable f)
    (mg : Measurable g) (lf : Local x₀ x₁ f) (lg : Local x₁ x₂ g) :
    ∫ p : T × S, f (copy 0 p.1, B p.2) * g (copy 1 p.1, B p.2) ∂U.prod Q =
      avg P Q k B f * avg P Q k B g := by
  have := product_integral hB cc ck law ind (u := ![x₀, x₁]) (v := ![x₁, x₂])
    (F := ![f, g]) (by intro i; fin_cases i <;> simpa) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa)
  simpa [Fin.prod_univ_two, avg] using this

end Products

/-! ### Second moments -/

lemma increment_moment [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B) {x y : ℝ}
    (h0 : x < y) (h1 : y - x ≤ 1) :
    eLpNorm (fun σ => B σ y - B σ x) 2 Q ≤ ENNReal.ofReal (2 * Real.exp 8) := by
  have d0 : 0 < y - x := sub_pos.2 h0
  have s0 := Real.sqrt_pos.2 d0
  have s1 : √(y - x) ≤ 1 := Real.sqrt_le_one.2 h1
  have l := increment_law hB x y
  rw [abs_of_pos d0, ← Real.sq_sqrt d0.le] at l
  refine le_trans (eLpNorm_mono_real
    ((value_measurable hB y).sub (value_measurable hB x)).aestronglyMeasurable fun σ => ?_)
    (exp_abs_moment s0 l)
  rw [Real.norm_eq_abs]
  set z := |B σ y - B σ x|
  have z0 : 0 ≤ z := abs_nonneg _
  have a1 : z ≤ z / √(y - x) := le_div_self z0 s0 s1
  have a2 : 0 ≤ z / √(y - x) := by positivity
  calc z ≤ 2 * z / √(y - x) := by rw [mul_div_assoc]; linarith
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- A sum of four functions with a second moment, and a constant. -/
lemma sum_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → E} {g : Fin 4 → X → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (mf : AEStronglyMeasurable f μ) (hg : ∀ i, eLpNorm (g i) 2 μ ≤ ENNReal.ofReal A)
    (h : ∀ x, ‖f x‖ ≤ 3 * (∑ i, |g i x| + 2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (3 * (4 * A + 2)) := by
  have mg (i : Fin 4) : AEStronglyMeasurable (g i) μ :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hg i).trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  have e : (fun x => 3 * (∑ i, |g i x| + 2)) =
      (3 : ℝ) • ((∑ i, fun x => |g i x|) + fun _ => (2 : ℝ)) := by
    ext x; simp
  refine (eLpNorm_mono_real mf h).trans ?_
  rw [e]
  refine (eLpNorm_const_smul_le).trans ?_
  have s1 : eLpNorm (∑ i, fun x => |g i x|) 2 μ ≤ ENNReal.ofReal (4 * A) := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    calc _ ≤ ∑ _i : Fin 4, ENNReal.ofReal A := Finset.sum_le_sum fun i _ => by
          have : eLpNorm (fun x => |g i x|) 2 μ = eLpNorm (g i) 2 μ :=
            eLpNorm_norm (g i) (mg i)
          rw [this]; exact hg i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have s2 : eLpNorm (fun _ : X => (2 : ℝ)) 2 μ ≤ ENNReal.ofReal 2 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]
    simp [Real.eNorm_eq_ofReal_abs]
  have s3 := (eLpNorm_add_le (μ := μ) (f := ∑ i, fun x => |g i x|)
    (g := fun _ : X => (2 : ℝ)) one_le_two).trans (add_le_add s1 s2)
  calc _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (4 * A + 2) := by
        refine mul_le_mul' (le_of_eq ?_) (s3.trans_eq ?_)
        · simp [Real.eNorm_eq_ofReal_abs]
        · rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]

/-- A bounded function. -/
lemma bounded_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → E} {A : ℝ} (hA : 3 ≤ A)
    (mf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ 3) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal A := by
  refine (eLpNorm_mono_real (g := fun _ => (3 : ℝ)) mf h).trans ?_
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hA

end TetrominoDeposition.Goe.Jump
