/-
Le Chen. Proof: the scales between two ages s and U at which A²/s loses
at most the factor 1 - δ. The ratios of E:mix-n-39-3 and the size of the gain at a fixed
slope. Each A ≥ 1 is the scale of the age A / K(1/A), so no continuity of the scale is needed.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExcessTarget
import TetrominoDeposition.Speed.StrictSpeedClosure
import TetrominoDeposition.Speed.RandomSlopeZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Excess

open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- K(u) = g(u) - g(0). -/
def gainAt (u : ℝ) : ℝ := X.speed u - X.speed 0

lemma gainAt_pos {u : ℝ} (hu : 0 < u) : 0 < gainAt X u := sub_pos.2 (Speed.speed_gain X hu)

/-- K(u)/u grows with u. -/
lemma gainAt_slope {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : gainAt X u * v ≤ gainAt X v * u := by
  have hv := hu.trans_le huv
  have h := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ v)
    (sub_nonneg.2 ((div_le_one hv).2 huv)) (div_nonneg hu.le hv.le) (sub_add_cancel 1 (u/v))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hv.ne'] at h
  have h' : X.speed u ≤ X.speed 0 + u/v * gainAt X v := by unfold gainAt; linarith
  have := mul_le_mul_of_nonneg_right h' hv.le
  rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hv.ne'] at this
  unfold gainAt at *
  linarith

variable {X}

lemma scale_pos {s A : ℝ} (h : IsScale X s A) : 0 < A := one_pos.trans_le h.1

lemma scale_gain {s A : ℝ} (h : IsScale X s A) : s * gainAt X (1/A) = A := h.2

lemma age_pos {s A : ℝ} (h : IsScale X s A) : 0 < s :=
  pos_of_mul_pos_left ((scale_gain h).symm ▸ scale_pos h)
    (gainAt_pos X (one_div_pos.2 (scale_pos h))).le

/-- The age of the scale A. -/
lemma scale_exists {A : ℝ} (hA : 1 ≤ A) : ∃ s, IsScale X s A :=
  ⟨A / gainAt X (1/A), hA,
    div_mul_cancel₀ _ (gainAt_pos X (one_div_pos.2 (one_pos.trans_le hA))).ne'⟩

/-- A²/s = A K(1/A). -/
lemma ratio_eq {s A : ℝ} (h : IsScale X s A) : A ^ 2 / s = A * gainAt X (1/A) := by
  rw [div_eq_iff (age_pos h).ne']
  linear_combination (-A) * scale_gain h

/-- The ratio A²/s does not grow with the scale. -/
lemma ratio_anti {s t A B : ℝ} (hs : IsScale X s A) (ht : IsScale X t B) (h : A ≤ B) :
    B ^ 2 / t ≤ A ^ 2 / s := by
  have hA := scale_pos hs
  have hB := scale_pos ht
  have := gainAt_slope X (one_div_pos.2 hB) (one_div_le_one_div_of_le hA h)
  rw [ratio_eq hs, ratio_eq ht]
  rw [mul_one_div, mul_one_div, div_le_div_iff₀ hA hB] at this
  linarith

/-- A smaller scale belongs to a smaller age. -/
lemma age_mono {s t A B : ℝ} (hs : IsScale X s A) (ht : IsScale X t B) (h : A ≤ B) : s ≤ t := by
  have hA := scale_pos hs
  have := ratio_anti hs ht h
  rw [div_le_div_iff₀ (age_pos ht) (age_pos hs)] at this
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le h 2) (age_pos hs).le
  exact le_of_mul_le_mul_left (h2.trans this) (by positivity)

lemma scale_lt {s t A B : ℝ} (hs : IsScale X s A) (ht : IsScale X t B) (h : A < B) : s < t := by
  refine (age_mono hs ht h.le).lt_of_ne fun he => ?_
  subst he
  have hA := scale_pos hs
  have h1 := ratio_anti hs ht h.le
  rw [div_le_div_iff_of_pos_right (age_pos hs)] at h1
  exact absurd (pow_lt_pow_left₀ h hA.le two_ne_zero) (not_lt.2 h1)

lemma scale_mono {s t A B : ℝ} (hs : IsScale X s A) (ht : IsScale X t B) (h : s ≤ t) : A ≤ B :=
  not_lt.1 fun hlt => absurd (scale_lt ht hs hlt) (not_lt.2 h)

/-- Between two ages with this property the ratio is constant up to the factor 1 - δ. -/
structure Flat (X : Diagram S) (δ s U A B : ℝ) : Prop where
  low : IsScale X s A
  high : IsScale X U B
  pos : 0 < δ
  half : δ ≤ 1/2
  flat : (1 - δ) * (A ^ 2 / s) ≤ B ^ 2 / U

variable {δ s U A B : ℝ}

lemma Flat.ratio (h : Flat X δ s U A B) {x y a b : ℝ} (hx : IsScale X x a) (hy : IsScale X y b)
    (hsx : s ≤ x) (hyU : y ≤ U) : (1 - δ) * (a ^ 2 / x) ≤ b ^ 2 / y :=
  (mul_le_mul_of_nonneg_left (ratio_anti h.low hx (scale_mono h.low hx hsx))
    (by linarith [h.half])).trans
      (h.flat.trans (ratio_anti hy h.high (scale_mono hy h.high hyU)))

/-- The squares of the scales grow at least like half the ages. -/
lemma Flat.square (h : Flat X δ s U A B) {x y a b n : ℝ} (hx : IsScale X x a) (hy : IsScale X y b)
    (hsx : s ≤ x) (hyU : y ≤ U) (hn : n * x ≤ y) : n * a ^ 2 ≤ 2 * b ^ 2 := by
  have hx0 := age_pos hx
  have hy0 := age_pos hy
  have h1 := h.ratio hx hy hsx hyU
  have h2 : 1/2 * (a ^ 2 / x) ≤ b ^ 2 / y :=
    (mul_le_mul_of_nonneg_right (by linarith [h.half]) (by positivity)).trans h1
  rw [← mul_div_assoc, div_le_div_iff₀ hx0 hy0] at h2
  have h3 := mul_le_mul_of_nonneg_right hn (sq_nonneg a)
  refine le_of_mul_le_mul_right ?_ hx0
  linarith

/-- The gain of the speed at the slope h, over the age t: t K(h) = R h b² with 1 ≤ R ≤ 1/(1-δ)
as soon as 1/h is the scale of an age v between s and t. -/
lemma Flat.slope (h : Flat X δ s U A B) {v t b u : ℝ} (hu : 0 < u) (hv : IsScale X v (1/u))
    (ht : IsScale X t b) (hsv : s ≤ v) (hvU : v ≤ U) (hst : s ≤ t) (htU : t ≤ U) :
    (1 - δ) * (u * b ^ 2) ≤ t * gainAt X u ∧ (1 - δ) * (t * gainAt X u) ≤ u * b ^ 2 ∧
      (v ≤ t → u * b ^ 2 ≤ t * gainAt X u) := by
  have hv0 := age_pos hv
  have ht0 := age_pos ht
  have hg : v * gainAt X u = 1/u := by simpa only [one_div_one_div] using scale_gain hv
  have hr : (1/u) ^ 2 / v = gainAt X u / u := by
    rw [ratio_eq hv, one_div_one_div]
    ring
  have key (c : ℝ) : (c * (b ^ 2 / t) ≤ gainAt X u / u ↔ c * (u * b ^ 2) ≤ t * gainAt X u) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht0 hu]
    constructor <;> intro h <;> linarith
  refine ⟨(key _).1 (hr ▸ h.ratio ht hv hst hvU), ?_, fun hvt => ?_⟩
  · have := h.ratio hv ht hsv htU
    rw [hr, ← mul_div_assoc, div_le_div_iff₀ hu ht0] at this
    linarith
  · have := (key 1).1 (by
      rw [one_mul, ← hr]
      exact ratio_anti hv ht (scale_mono hv ht hvt))
    rwa [one_mul] at this

/-- E:mix-n-39-3 at every age far from both ends. -/
theorem Flat.slow (h : Flat X δ s U A B) {L t a : ℝ} (hL : 2 ≤ L) (ht : IsScale X t a)
    (hlow : 2 * L ^ 2 * s ≤ t) (hup : t ≤ U / (2 * L ^ 2)) : SlowAt X t a L δ := by
  have hL0 : 0 < L := by linarith
  have hs0 := age_pos h.low
  have ht0 := age_pos ht
  have ha := scale_pos ht
  have hd : 0 < 1 - δ := by linarith [h.half]
  have hup' : 2 * L ^ 2 * t ≤ U := by
    rw [le_div_iff₀ (by positivity)] at hup
    linarith
  have hL2 : L ≤ 2 * L ^ 2 := by nlinarith
  have hst : s ≤ t := (le_mul_of_one_le_left hs0.le (by nlinarith)).trans hlow
  have htU : t ≤ U := (le_mul_of_one_le_left ht0.le (by nlinarith)).trans hup'
  constructor
  · intro r b hr hr' hb
    have hr0 : 0 < r := (one_div_pos.2 hL0).trans_le hr
    have h1 : s ≤ r * t := by
      have h2 := mul_le_mul hr hlow (by positivity) hr0.le
      refine le_trans ?_ h2
      have : 1 / L * (2 * L ^ 2 * s) = 2 * L * s := by field_simp
      nlinarith
    have h2 : r * t ≤ U :=
      (mul_le_mul_of_nonneg_right (hr'.trans hL2) ht0.le).trans hup'
    have h3 := h.ratio ht hb hst h2
    have h4 := h.ratio hb ht h1 htU
    have he : b ^ 2 / (r * a ^ 2) = b ^ 2 / (r * t) / (a ^ 2 / t) := by field_simp
    have h0 : 0 < a ^ 2 / t := by positivity
    rw [he]
    refine ⟨(le_div_iff₀ h0).2 h3, (div_le_div_iff₀ h0 hd).2 ?_⟩
    linarith
  · intro p hp hp'
    have hp0 : 0 < p := (one_div_pos.2 hL0).trans_le hp
    have hu : 0 < p / a := by positivity
    have hsq := h.square h.low ht le_rfl htU hlow
    have hsq' := h.square ht h.high hst le_rfl hup'
    have hA := scale_pos h.low
    have hB := scale_pos h.high
    have h1 : L * A ≤ a := by
      refine le_of_sq_le_sq ?_ ha.le
      rw [mul_pow]
      linarith
    have h2 : L * a ≤ B := by
      refine le_of_sq_le_sq ?_ hB.le
      rw [mul_pow]
      linarith
    have h3 : A ≤ 1 / (p / a) := by
      rw [one_div_div, le_div_iff₀ hp0]
      nlinarith
    have h4 : 1 / (p / a) ≤ B := by
      rw [one_div_div, div_le_iff₀ hp0]
      have := (div_le_iff₀ hL0).1 hp
      nlinarith
    obtain ⟨v, hv⟩ := scale_exists (X := X) (h.low.1.trans h3)
    obtain ⟨h5, h6, -⟩ := h.slope hu hv ht (age_mono h.low hv h3) (age_mono hv h.high h4) hst htU
    have he : p / a * a ^ 2 = p * a := by field_simp
    rw [he] at h5 h6
    have hpa : 0 < p * a := by positivity
    refine ⟨(le_div_iff₀ hpa).2 h5, (div_le_div_iff₀ hpa hd).2 ?_⟩
    unfold gainAt at h6
    linarith

end TetrominoDeposition.Mix.Excess
