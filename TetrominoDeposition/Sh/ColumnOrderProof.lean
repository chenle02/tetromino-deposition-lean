/-
Le Chen. T:sh-order. Proof of ColumnReturn from the column formula of U2. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ColumnOrderTarget
public import TetrominoDeposition.Sh.Columns
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

namespace Column

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- The triangle inequality for standard deviations. -/
lemma sd_add (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    √(variance (X + Y) P) ≤ √(variance X P) + √(variance Y P) := by
  have hq : ∀ s : ℝ, 0 ≤ variance X P * (s * s) + (2 * covariance X Y P) * s + variance Y P := by
    intro s
    have h := variance_add (hX.const_mul s) hY
    have hv := variance_const_mul s X P
    have hc := covariance_const_mul_left (X := X) (Y := Y) (μ := P) s
    have h0 := variance_nonneg ((fun ω => s * X ω) + Y) P
    rw [h, hv, hc] at h0
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hx := variance_nonneg X P
  have hy := variance_nonneg Y P
  have hc : covariance X Y P ≤ √(variance X P) * √(variance Y P) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [Real.sqrt_le_left (by positivity), variance_add hX hY]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The columns are 2 F(0) + 2 (F(-1) - F(0))₊, and the last term has standard deviation at most
twice the L² norm of F(-1) - F(0). -/
lemma deviation : ColumnDeviation.{u} := by
  intro Ω _ P _ N hN t F H D
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event hN] with ω hω using hω.1
  have he : ∀ᵐ ω ∂P, H ω = 2 * F ω + 2 * max (D ω) 0 := by
    filter_upwards [hg] with ω hω
    have h := (flatColumns (N ω) hω t 0).1
    change ((flow raise (N ω) (fun _ => (10, false)) 0 0 t 0 : ℕ) : ℝ) = _
    rw [h]
    change 2 * max (xi 1 (N ω) t 0 (0-1)) (xi 1 (N ω) t 0 0) = 2 * xi 1 (N ω) t 0 0 +
      2 * max (xi 1 (N ω) t 0 (-1) - xi 1 (N ω) t 0 0) 0
    rw [zero_sub]
    rcases le_total (xi 1 (N ω) t 0 (-1)) (xi 1 (N ω) t 0 0) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, max_eq_left (sub_nonneg.2 h)]; ring
  refine ⟨he, fun hf hd => ?_⟩
  have hp : MemLp (fun ω => max (D ω) 0) 2 P := hd.pos_part
  have h2p : MemLp (fun ω => 2 * max (D ω) 0) 2 P := hp.const_mul 2
  have h2f : MemLp (fun ω => 2 * F ω) 2 P := hf.const_mul 2
  have he' : H =ᵐ[P] (fun ω => 2 * F ω) + fun ω => 2 * max (D ω) 0 := he
  have hh : MemLp H 2 P := (memLp_congr_ae he').2 (h2f.add h2p)
  refine ⟨hh, ?_⟩
  have two (Z : Ω → ℝ) : √(variance (fun ω => 2 * Z ω) P) = 2 * √(variance Z P) := by
    rw [variance_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hm : √(variance (fun ω => max (D ω) 0) P) ≤ √(∫ ω, D ω ^ 2 ∂P) := by
    apply Real.sqrt_le_sqrt
    refine (variance_le_expectation_sq hp.aestronglyMeasurable).trans ?_
    refine integral_mono_ae hp.integrable_sq hd.integrable_sq (.of_forall fun ω => ?_)
    change max (D ω) 0 ^ 2 ≤ D ω ^ 2
    rcases le_total (D ω) 0 with h | h
    · rw [max_eq_right h]; simpa using sq_nonneg (D ω)
    · rw [max_eq_left h]
  have h1 := sd_add h2f h2p
  rw [← variance_congr he', two, two] at h1
  have hn : (fun ω => 2 * F ω) =ᵐ[P] H + fun ω => (-1) * (2 * max (D ω) 0) := by
    filter_upwards [he] with ω hω
    simp only [Pi.add_apply]; rw [hω]; ring
  have h3 := sd_add hh (h2p.const_mul (-1))
  rw [← variance_congr hn, two, variance_const_mul (-1)] at h3
  rw [show ((-1:ℝ))^2 = 1 by norm_num, one_mul, two] at h3
  rw [abs_le]; constructor <;> linarith

lemma cube (t : ℝ) (ht : 0 ≤ t) : t ^ (2/3 : ℝ) = (t ^ (1/3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

end Column

/-- **W10.** -/
theorem columnReturn : ColumnReturn.{u} := by
  refine ⟨Column.deviation, ?_⟩
  rintro ⟨c, C, t₀, hc, hC, h0, hA⟩ ⟨K, t₁, hS⟩
  let k := √(max K 0)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  refine ⟨c, max C ((2*√C + √c)^2), max (max t₀ t₁) ((2*k/√c)^3), hc, hC.trans (le_max_left ..),
    h0.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro Ω _ P _ N hN t ht
  have ht0 : t₀ ≤ t := (le_max_left ..).trans ((le_max_left ..).trans ht)
  have ht1 : t₁ ≤ t := (le_max_right ..).trans ((le_max_left ..).trans ht)
  have ht2 : (2*k/√c)^3 ≤ (t:ℝ) := (le_max_right ..).trans ht
  obtain ⟨hf, hlo, hhi⟩ := hA Ω P N hN t ht0
  obtain ⟨hd, hK⟩ := hS Ω P N hN t ht1
  obtain ⟨hh, hdev⟩ := (Column.deviation Ω P N hN t).2 hf hd
  have htn : (0:ℝ) ≤ t := t.2
  set b := (t:ℝ) ^ (1/3 : ℝ) with hb
  have hb0 : 0 ≤ b := Real.rpow_nonneg htn _
  have hb2 : 2*k ≤ √c * b := by
    have hq : 0 ≤ 2*k/√c := by positivity
    have := Real.rpow_le_rpow (by positivity) ht2 (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq] at this
    norm_num at this
    rw [div_le_iff₀ hsc] at this
    have e : (t:ℝ)^(1/3:ℝ) = b := rfl
    rw [e] at this
    linarith
  rw [Column.cube _ htn] at hlo hhi
  have hsd : √(∫ ω, (flatAnchor N t (-1) ω - flatAnchor N t 0 ω)^2 ∂P) ≤ k :=
    Real.sqrt_le_sqrt (hK.trans (le_max_left ..))
  have hl : √c * b ≤ √(variance (flatAnchor N t 0) P) := by
    apply Real.le_sqrt_of_sq_le; rw [mul_pow, Real.sq_sqrt hc.le]; exact hlo
  have hu : √(variance (flatAnchor N t 0) P) ≤ √C * b := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (hc.le.trans hC)]; exact hhi
  have hv := Real.sq_sqrt (variance_nonneg (flatColumn N t 0) P)
  rw [abs_le] at hdev
  have l1 : √c * b ≤ √(variance (flatColumn N t 0) P) := by linarith [hdev.1]
  have l2 : √(variance (flatColumn N t 0) P) ≤ (2*√C + √c) * b := by linarith [hdev.2]
  have hb' : 0 ≤ b^2 := by positivity
  unfold OrderAt
  rw [Column.cube _ htn]
  refine ⟨⟨hf, hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hb')⟩, hh, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by positivity) l1 2
    rw [mul_pow, Real.sq_sqrt hc.le, hv] at this; exact this
  · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) l2 2
    rw [mul_pow, hv] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hb')

end TetrominoDeposition.Sh
