/-
Le Chen. L:power-ranges from L:power-many, with constants that do
not depend on the fraction. Book, Chapter 14, L:power-range-tests and L:power-ranges.
-/
module

public import TetrominoDeposition.Mix.MedianRange
public import TetrominoDeposition.Mix.MedianTarget
public import TetrominoDeposition.Mix.MedianBill
public import TetrominoDeposition.Mix.SpeedGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

lemma quiet_cutoff (q : ℝ) :
    ∀ᶠ T : ℝ in atTop, 2*Real.exp (5 - tp T 248/4) ≤ T^(-15*q) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15*q/(248/1000)) (1/4)
    (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 248/1000))
  filter_upwards [h1.eventually_le_const (show (0:ℝ) < Real.exp (-5)/2 by positivity),
    eventually_ge_atTop 1] with T hT h1
  have hT0 := zero_lt_one.trans_le h1
  simp only [comp_apply] at hT
  rw [← Real.rpow_mul hT0.le, mul_div_cancel₀ _ (by norm_num : (248:ℝ)/1000 ≠ 0)] at hT
  have hp := Real.rpow_pos_of_pos hT0 (15*q)
  rw [show -15*q = -(15*q) by ring, Real.rpow_neg hT0.le, ← one_div, le_div_iff₀ hp]
  have e : Real.exp (5 - tp T 248/4) = Real.exp 5*Real.exp (-(1/4)*T^((248:ℝ)/1000)) := by
    rw [← Real.exp_add]; congr 1; unfold tp; ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*Real.exp 5 by positivity)
  have h3 : 2*Real.exp 5*(Real.exp (-5)/2) = 1 := by
    rw [mul_div_assoc', mul_right_comm, mul_assoc 2, ← Real.exp_add]
    norm_num
  rw [h3] at h2
  linarith

theorem ranges_of_many (hm : UniformMany.{v}) : UniformRanges.{v} := by
  intro b hb
  obtain ⟨C,hC,hm⟩ := hm b hb
  obtain ⟨H₀,big⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually (base_eventually (4096000*C^3))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2040000:ℝ)))
  have hC3 : 1 ≤ C^3 := one_le_pow₀ hC
  refine ⟨135168*C^3,by linarith,H₀,fun H hH => ?_⟩
  obtain ⟨hCA,hH⟩ := big H hH
  have hH' : 204000 ≤ (H:ℝ) := by linarith
  have hq : 8 ≤ momentOrder H := (moment_large (K:=1) (ζ:=1) hH').1
  obtain ⟨T₁,hT₁,hm⟩ := hm (momentOrder H) hq
  obtain ⟨D,hD,tail⟩ := power_tail.{v} b hb (1/1000) (10000*momentOrder H+2) (by norm_num)
    (by linarith)
  let G := 1 + 8 * (Real.exp 1 + 1)
  have hG : 0 ≤ G := by positivity
  obtain ⟨T₂,cut⟩ := eventually_atTop.mp ((uniform_cutoff G b (periodRatio H)).and
    ((tp_grows (by norm_num : (0:ℝ) < 1) D).and
      ((tp_grows (by norm_num : (0:ℝ) < 248) (8+4*(G+b))).and (quiet_cutoff (momentOrder H)))))
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT K ζ hz hz' A R q h hK u r hu Z W π s hs
  have h₁ := (le_max_left _ _).trans hT
  obtain ⟨ht,hDT,hVT,hqT⟩ := cut T ((le_max_right _ _).trans hT)
  obtain ⟨hv,hlip,hsym,h0⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  obtain ⟨ha0,hrate⟩ := margin_rate (zero_lt_one.trans_le hb) ha
  have ht := ht X.speed a h0 ha.2.1 hrate
  have hf : RangeFrame h X.speed a u T R A r q s (W T) (Z s) :=
    window_frame (L:=s) hv he hH hK.1 hz hz' ht hu hs
  have ho := hf.ord
  have hT0 := zero_lt_one.trans_le hf.time
  have hA0 := zero_lt_one.trans_le ho.big
  have hs0 := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have num {x y : ℝ} (h : x/1000 = y) : tp T x = T^y := by rw [tp, h]
  have hS : StickyLaw X h a T q C D := by
    refine ⟨hC,zero_lt_one.trans_le hD,hDT,?_,?_⟩
    · intro t l w e g1 g2 g3 g4 g5 g6 g7 x
      rw [num (by norm_num : (-3:ℝ)/1000 = -3/1000)] at g3
      rw [num (by norm_num : (960:ℝ)/1000 = 96/100)] at g4
      rw [num (by norm_num : (480:ℝ)/1000 = 48/100)] at g6
      rw [num (by norm_num : (510:ℝ)/1000 = 51/100)] at g7
      exact (hm S X a ha T h₁ h ho.valid ho.tau ho.piece hK t l w e g1 g2 g3 g4 g5 g6 g7 x).2
    · intro l w e g1 g2 g3
      exact tail S X l w 0 g1 (g2.le.trans ha.2.1) e g3
  have hg : 1000*(4096*A*C^3) ≤ R := by
    have h1 := base_square (by linarith : (1:ℝ) ≤ H)
    have h2 := mul_le_mul_of_nonneg_right hCA hA0.le
    calc 1000*(4096*A*C^3) = 4096000*C^3*A := by ring
      _ ≤ A*A := h2
      _ ≤ R := h1
  refine ⟨?_,?_⟩
  · intro t x h2
    have h3 := clock_strips hf hS (own_slope hv he hf.slope hs0 hh ho.period) hf.duration le_rfl
      (X.physical t) x 1 le_rfl
    rw [pieceTolerance,div_self hs0.ne',Real.one_rpow,mul_one,one_mul,one_pow,mul_one,mul_one,
      strip_event X _ hs0.le, back_physical X h2] at h3
    refine (measureReal_mono ?_).trans (h3.trans
      (budget_scale ho.period r q (zero_lt_one.trans_le hf.level)))
    rintro ω ⟨z,hz,hz'⟩
    refine ⟨z,hz,lt_of_le_of_lt (add_le_add_right ?_ _) hz'⟩
    have : 0 < C^3*(A*Z s) := by positivity
    linarith
  · intro ν hν j hj hjs
    have hj' : (j:ℝ) ≤ 2*R := by
      have hR := zero_lt_one.trans_le ho.period
      have h1 := (mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg (α:=ℝ) j)).trans hjs.2
      rw [← mul_div_assoc, div_le_iff₀ hR] at h1
      exact le_of_mul_le_mul_right (by linarith) hT0
    refine clock_ranges hf hS hK hg hν (V := G+b) ?_ (by linarith) hVT hqT hj hj'
    intro w hw
    have h1 := (le_abs_self _).trans (hlip w 0)
    rw [sub_zero] at h1
    linarith [ha.2.1]

end TetrominoDeposition.Mix
