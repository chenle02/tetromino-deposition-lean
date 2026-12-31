/-
Le Chen. T4 of the short route, thirteenth part: the loss along one side. If the best path
starts along the bottom, the height exceeds the growth by a large amount only with small
probability. The left side follows by reflection.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Short
public import TetrominoDeposition.Goe.GeoTail.Long
public import TetrominoDeposition.Goe.GeoTail.Curve
public import TetrominoDeposition.Goe.GeoTail.Mirror
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-! ### Upper bounds for the ratios and the curve -/

lemma exp_lip {x y : ℝ} (xy : x ≤ y) (hy : |y| ≤ 1 / 10) :
    Real.exp y - Real.exp x ≤ 6 / 5 * (y - x) := by
  have a := (abs_le.1 (exp_near hy).2).2
  have b : Real.exp y ≤ 6 / 5 := by linarith
  have c : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
  have d := Real.add_one_le_exp (x - y)
  have e := mul_le_mul_of_nonneg_left d (Real.exp_pos y).le
  have f := mul_le_mul_of_nonneg_right b (sub_nonneg.2 xy)
  rw [← c] at e
  linarith

lemma label_lip {x y : ℝ} (xy : x ≤ y) (hx : |x| ≤ 1 / 10) :
    labelRatio y ≤ labelRatio x ∧ labelRatio x - labelRatio y ≤ y - x := by
  have a := exp_lip (neg_le_neg xy) (by rwa [abs_neg])
  have b := Real.exp_le_exp.2 (neg_le_neg xy)
  unfold labelRatio
  constructor <;> linarith

lemma keep_lip {x y : ℝ} (xy : x ≤ y) (hy : |y| ≤ 1 / 10) :
    keepRatio x ≤ keepRatio y ∧ keepRatio y - keepRatio x ≤ y - x := by
  have a := exp_lip xy hy
  have b := Real.exp_le_exp.2 xy
  unfold keepRatio
  constructor <;> linarith

lemma labelRatio_le {x : ℝ} (h : |x| ≤ 1 / 10) : labelRatio x ≤ 9 / 10 := by
  have := (ratio_near h).1
  unfold labelRatio
  linarith

lemma keepRatio_le {x : ℝ} (h : |x| ≤ 1 / 10) : keepRatio x ≤ 9 / 10 := by
  have := (ratio_near h).2
  unfold keepRatio
  linarith

lemma ratio_lip {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 9 / 10) :
    t / (1 - t) ^ 2 - s / (1 - s) ^ 2 ≤ 10000 * (t - s) := by
  have p : 1 / 10 ≤ 1 - t := by linarith
  have q : 1 / 10 ≤ 1 - s := by linarith
  have p2 : 1 / 100 ≤ (1 - t) ^ 2 := by nlinarith
  have q2 : 1 / 100 ≤ (1 - s) ^ 2 := by nlinarith
  have d : 1 / 10000 ≤ (1 - t) ^ 2 * (1 - s) ^ 2 := by nlinarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  have e : t * (1 - s) ^ 2 - (1 - t) ^ 2 * s = (t - s) * (1 - s * t) := by ring
  have f : (t - s) * (1 - s * t) ≤ (t - s) * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have g := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 10000 * (t - s))
  rw [e]
  linarith

lemma curve_lip {m n x y : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (hx : |x| ≤ 1 / 10) (xy : x ≤ y)
    (hy : |y| ≤ 1 / 10) : curve m n y - curve m n x ≤ 10000 * (m + n) * (y - x) := by
  have a := ratio_lip (keepRatio_mem hx).1.le (keep_lip xy hy).1 (keepRatio_le hy)
  have b := ratio_lip (labelRatio_mem hy).1.le (label_lip xy hx).1 (labelRatio_le hx)
  have a' : rise y - rise x ≤ 10000 * (y - x) := by
    have := (keep_lip xy hy).2
    unfold rise
    unfold keepRatio at a this
    linarith
  have b' : fall x - fall y ≤ 10000 * (y - x) := by
    have := (label_lip xy hx).2
    unfold fall
    unfold labelRatio at b this
    linarith
  have c := mul_le_mul_of_nonneg_left a' n0
  have d := mul_le_mul_of_nonneg_left b' m0
  unfold curve
  linarith

lemma mean_lip {s t : ℝ} (st : s ≤ t) (t1 : t ≤ 9 / 10) :
    mean t - mean s ≤ 100 * (t - s) := by
  have d : 1 / 100 ≤ (1 - t) * (1 - s) := by nlinarith
  unfold mean
  rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
  have := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 100 * (t - s))
  linarith

lemma mean_le {s : ℝ} (s1 : s ≤ 9 / 10) : mean s ≤ 9 := by
  unfold mean
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma pot_minus (m n x : ℝ) : pot (-m) (-n) x = -pot m n x := by unfold pot; ring

lemma slope_minus (m n x : ℝ) : slope (-m) (-n) x = -slope m n x := by unfold slope; ring

lemma curve_minus (m n x : ℝ) : curve (-m) (-n) x = -curve m n x := by unfold curve; ring

/-! ### The first side in the stationary model -/

/-- A square root in the bound of a probability. -/
lemma sq_exp {p : ℝ≥0∞} {A E : ℝ} (h : p ^ 2 ≤ ENNReal.ofReal (Real.exp A)) (AE : A ≤ -(2 * E)) :
    p ≤ ENNReal.ofReal (Real.exp (-E)) := by
  by_contra c
  have c := not_le.1 c
  have e : ENNReal.ofReal (Real.exp (-(2 * E))) =
      ENNReal.ofReal (Real.exp (-E)) * ENNReal.ofReal (Real.exp (-E)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have l := ENNReal.mul_lt_mul c c
  rw [← e, ← sq] at l
  exact absurd (h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 AE))) (not_le.2 l)

/-- The best path starts along the bottom. -/
def Bottom (m n : ℕ) : Set (Slot m n → ℕ) :=
  {y | height (noBot y) (m + 1) (n + 1) ≤ height (noLeft y) (m + 1) (n + 1)}

/-- The best path starts along the left side. -/
def Side (m n : ℕ) : Set (Slot m n → ℕ) :=
  {y | height (noLeft y) (m + 1) (n + 1) ≤ height (noBot y) (m + 1) (n + 1)}

/-- Larger bottom edges make a start along the bottom more likely. -/
lemma bottom_mono {a a' b : ℝ} (ha : 0 < a) (aa : a ≤ a') (ha' : a' < 1) (hb : 0 < b ∧ b < 1) :
    model m n a b (1 / 2) (Bottom m n) ≤ model m n a' b (1 / 2) (Bottom m n) := by
  have half : (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 := by norm_num
  refine pi_couple (r := ratio a' b (1 / 2)) (r' := ratio a b (1 / 2)) ?_ ?_ ?_
  · rintro (l | l | l)
    exacts [⟨ha.trans_le aa, ha'⟩, hb, half]
  · rintro (l | l | l)
    exacts [⟨ha, aa.trans_lt ha'⟩, hb, half]
  intro u h
  have e : noBot (fun l : Slot m n => quant (ratio a' b (1 / 2) l) (u l)) =
      noBot fun l => quant (ratio a b (1 / 2) l) (u l) := by
    funext l; rcases l with l | l | l <;> rfl
  have f (l : Slot m n) : noLeft (fun l : Slot m n => quant (ratio a b (1 / 2) l) (u l)) l ≤
      noLeft (fun l => quant (ratio a' b (1 / 2) l) (u l)) l := by
    rcases l with l | l | l
    exacts [quant_mono ha aa ha' _, le_rfl, le_rfl]
  change height (noBot _) _ _ ≤ height (noLeft _) _ _
  rw [e]
  exact le_trans h (long_height_mono f _ _)

/-- Larger left edges make a start along the left side more likely. -/
lemma side_mono {a b b' : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b) (bb : b ≤ b') (hb' : b' < 1) :
    model m n a b (1 / 2) (Side m n) ≤ model m n a b' (1 / 2) (Side m n) := by
  have half : (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 := by norm_num
  refine pi_couple (r := ratio a b' (1 / 2)) (r' := ratio a b (1 / 2)) ?_ ?_ ?_
  · rintro (l | l | l)
    exacts [ha, ⟨hb.trans_le bb, hb'⟩, half]
  · rintro (l | l | l)
    exacts [ha, ⟨hb, bb.trans_lt hb'⟩, half]
  intro u h
  have e : noLeft (fun l : Slot m n => quant (ratio a b' (1 / 2) l) (u l)) =
      noLeft fun l => quant (ratio a b (1 / 2) l) (u l) := by
    funext l; rcases l with l | l | l <;> rfl
  have f (l : Slot m n) : noBot (fun l : Slot m n => quant (ratio a b (1 / 2) l) (u l)) l ≤
      noBot (fun l => quant (ratio a b' (1 / 2) l) (u l)) l := by
    rcases l with l | l | l
    exacts [le_rfl, quant_mono hb bb hb' _, le_rfl]
  change height (noLeft _) _ _ ≤ height (noBot _) _ _
  rw [e]
  exact le_trans h (long_height_mono f _ _)

/-- Above the best parameter a start along the bottom is unlikely. -/
theorem bottom_small {x r k E : ℝ} (r0 : 0 < r) (h1 : -(1 / 10) ≤ x - 2 * r) (h2 : x ≤ 1 / 10)
    (h : ∀ y ∈ Icc (x - 2 * r) x, k ≤ curve (m + 1) (n + 1) y) (hE : 2 * E ≤ k * r ^ 2) :
    model m n (labelRatio x) (keepRatio x) (1 / 2) (Bottom m n) ≤
      ENNReal.ofReal (Real.exp (-E)) := by
  have ax : |x| ≤ 1 / 10 := abs_le.2 ⟨by linarith, h2⟩
  have ar : |x - r| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have at' : |x - 2 * r| ≤ 1 / 10 := abs_le.2 ⟨h1, by linarith⟩
  refine (bottom_mono (labelRatio_mem ax).1 (label_lip (by linarith : x - r ≤ x) ar).1
    (labelRatio_mem ar).2 (keepRatio_mem ax)).trans ?_
  exact sq_exp (bottom_first r0.le ax ar at') ((pot_second r0 h1 h2 h).trans (by linarith))

/-- Below the best parameter a start along the left side is unlikely. -/
theorem side_small {x r k E : ℝ} (r0 : 0 < r) (h1 : -(1 / 10) ≤ x) (h2 : x + 2 * r ≤ 1 / 10)
    (h : ∀ y ∈ Icc x (x + 2 * r), curve (m + 1) (n + 1) y ≤ -k) (hE : 2 * E ≤ k * r ^ 2) :
    model m n (labelRatio x) (keepRatio x) (1 / 2) (Side m n) ≤
      ENNReal.ofReal (Real.exp (-E)) := by
  have ax : |x| ≤ 1 / 10 := abs_le.2 ⟨h1, by linarith⟩
  have ar : |x + r| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have at' : |x + 2 * r| ≤ 1 / 10 := abs_le.2 ⟨by linarith, h2⟩
  refine (side_mono (labelRatio_mem ax) (keepRatio_mem ax).1
    (keep_lip (by linarith : x ≤ x + r) ar).1 (keepRatio_mem ar).2).trans ?_
  refine sq_exp (left_first r0.le ax ar at') ?_
  have p := pot_second (m := -((m : ℝ) + 1)) (n := -((n : ℝ) + 1)) (x := x + 2 * r) (k := k) r0
    (by linarith) h2 fun y hy => by
      rw [curve_minus]
      linarith [h y ⟨by linarith [hy.1], hy.2⟩]
  rw [show x + 2 * r - r = x + r by ring, show x + 2 * r - 2 * r = x by ring, pot_minus, pot_minus,
    pot_minus] at p
  linarith

/-! ### The height is rarely small -/

theorem height_low {w z M A : ℝ} (wz : w < z) (hw : |w| ≤ 1 / 10) (hz : |z| ≤ 1 / 10)
    (h : ∀ y ∈ Icc w z, M ≤ slope (m + 1) (n + 1) y) :
    mixedModel m n w z {y | (height y (m + 1) (n + 1) : ℝ) ≤ M - A} ≤
      ENNReal.ofReal (Real.exp (-((z - w) * A))) := by
  have p := pot_le (m := -((m : ℝ) + 1)) (n := -((n : ℝ) + 1)) (M := -M) wz (abs_le.1 hw).1
    (abs_le.1 hz).2 fun y hy => by rw [slope_minus]; linarith [h y hy]
  rw [pot_minus, pot_minus] at p
  have mk := mul_meas_ge_le_lintegral (μ := mixedModel m n w z)
    (f := fun y => ENNReal.ofReal (Real.exp ((w - z) * height y (m + 1) (n + 1))))
    (measurable_of_countable _) (ENNReal.ofReal (Real.exp ((w - z) * (M - A))))
  rw [moment_pot hz hw] at mk
  have sub : mixedModel m n w z {y | (height y (m + 1) (n + 1) : ℝ) ≤ M - A} ≤
      mixedModel m n w z {y | ENNReal.ofReal (Real.exp ((w - z) * (M - A))) ≤
        ENNReal.ofReal (Real.exp ((w - z) * height y (m + 1) (n + 1)))} :=
    measure_mono fun y hy => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hy (by linarith)))
  refine sub.trans ?_
  have E0 : ENNReal.ofReal (Real.exp ((w - z) * (M - A))) ≠ 0 := by simpa using Real.exp_pos _
  refine (ENNReal.mul_le_mul_iff_right E0 ENNReal.ofReal_ne_top).1 (mk.trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith

/-! ### One side -/

/-- The growth is much below the level h, the height is above it, and the best path starts along
the bottom. -/
def Lost (m n : ℕ) (R h : ℝ) : Set (Slot m n → ℕ) :=
  {y | (grow (cellsOf y) (m + 1) (n + 1) : ℝ) + R ≤ h ∧ h < height y (m + 1) (n + 1)} ∩
    Bottom m n

theorem lost_small {a b c b1 d x t R h : ℝ} {K : ℕ} {e : ℝ≥0∞} (hK : K ≤ m)
    (ab : a * b = 1 / 2) (cb : c * b1 = 1 / 2) (ha : 0 < a) (a1 : a ≤ 9 / 10) (hb : 0 < b ∧ b < 1)
    (hc : 0 < c) (c1 : c ≤ 9 / 10) (hb1 : 0 < b1) (bd : b1 ≤ d) (hd : d < 1) (x0 : 0 < x)
    (x1 : x ≤ 1 / 40) (hR : ∀ k : ℕ, k ≤ K → (k + 1) * mean c - k * mean a + 2 * t ≤ R)
    (near : model m n a b (1 / 2) (Bottom m n) ≤ e)
    (far : model (m - K) n c b1 (1 / 2) (Bottom (m - K) n) ≤ e)
    (walk : ENNReal.ofReal (Real.exp (200 * (K + 1) * x ^ 2 - x * t)) ≤ e) :
    model m n c d (1 / 2) (Lost m n R h) ≤ 4 * e := by
  have s := short_gain (m := m) (n := n) hK ha a1 hb hc c1 ⟨hb1.le.trans bd, hd⟩ x0 x1 hR
  have l := long_exit (m := m) (n := n) hK ⟨hc, by linarith⟩ hb1 bd hd
  rw [ab] at s
  rw [cb] at l
  have s' := s.trans (add_le_add near (mul_le_mul_right walk 2))
  have l' := l.trans far
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add s' l').trans_eq (by ring)))
  rintro y ⟨⟨h1, h2⟩, h3⟩
  have e1 : height y (m + 1) (n + 1) = height (noLeft y) (m + 1) (n + 1) := by
    rw [height_max]; exact max_eq_left h3
  obtain ⟨k, km, hk⟩ := exit_exists y m n
  rcases le_total k K with kK | kK
  · refine Or.inl ⟨k, kK, ?_⟩
    have hk' : (height y (m + 1) (n + 1) : ℝ) ≤ ((∑ i ∈ Finset.range (k + 1), y (bot i) : ℕ) : ℝ) +
        grow (shift k (cellsOf y)) (m + 1 - k) (n + 1) := by
      rw [e1]; exact_mod_cast hk
    linarith
  · exact Or.inr ⟨k, kK, km, by rw [e1]; exact hk⟩

/-! ### Reflection -/

lemma flip_meas {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (A : Set (Slot n m → ℕ)) :
    model n m b a (1 / 2) A = model m n a b (1 / 2) (flip ⁻¹' A) := by
  rw [← flip_law (m := m) (n := n) (s := 1 / 2) ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ (by norm_num),
    Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet]

lemma flip_bottom : (flip : (Slot m n → ℕ) → _) ⁻¹' Bottom n m = Side m n := by
  ext x
  change height (noBot (flip x)) _ _ ≤ height (noLeft (flip x)) _ _ ↔ _
  rw [noBot_flip, noLeft_flip, height_flip, height_flip]
  rfl

lemma flip_lost (R h : ℝ) : (flip : (Slot m n → ℕ) → _) ⁻¹' Lost n m R h =
    {y | (grow (cellsOf y) (m + 1) (n + 1) : ℝ) + R ≤ h ∧ h < height y (m + 1) (n + 1)} ∩
      Side m n := by
  rw [Lost, preimage_inter, flip_bottom]
  congr 1
  ext x
  have e : cellsOf (flip x) = fun a b => cellsOf x b a := by
    funext a b; exact cells_flip x b a
  change (grow (cellsOf (flip x)) _ _ : ℝ) + R ≤ h ∧ h < height (flip x) _ _ ↔ _
  rw [e, grow_flip, height_flip]
  rfl

end TetrominoDeposition.Goe.GeoTail
