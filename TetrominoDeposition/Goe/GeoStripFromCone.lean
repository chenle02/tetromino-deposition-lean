/-
Le Chen. T5 of the short route: the lattice strip from the point tails and the modulus in a cone.

The labels are cut into closed cells of width b = ⌊L^(2/3)⌋, with b + 1 labels each; neighbouring
cells share one label. A cell of starts and a cell of ends whose
corner lies in the cone is bounded from the corner by `Crossing`, three uses of the modulus and one
point tail, with the parameter u + |k| for the cell number k. If the cell fails the near test
with d = min(δ, 1/12), the displacement x of each pair satisfies d L^(1/3) ≤ 2|x| + 6.
The additive term covers small L, where x can be zero. The point tail with parameter u + η x²
gives a factor exp(-η x²) that pays for the union over at most 6 L² pairs, for every L.
-/
module

public import TetrominoDeposition.Goe.GeoConeTarget

public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe
namespace Geo
namespace StripCells

/-! ### The units -/

lemma units {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ (L : ℝ) ^ (1 / 3 : ℝ) ∧ (L : ℝ) ^ (2 / 3 : ℝ) = ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ∧
      ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (L : ℝ) := by
  have h0 : (0 : ℝ) ≤ L := L.cast_nonneg
  refine ⟨Real.one_le_rpow (by exact_mod_cast hL) (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num

/-- The width of a cell. -/
def width (L : ℕ) : ℕ := ⌊(L : ℝ) ^ (2 / 3 : ℝ)⌋₊

lemma width_facts {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ (L : ℝ) ^ (2 / 3 : ℝ) ∧ 1 ≤ width L ∧ (width L : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) ∧
      (L : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * width L ∧ width L ≤ L := by
  obtain ⟨hS, hN, hS3⟩ := units hL
  have h1 : 1 ≤ (L : ℝ) ^ (2 / 3 : ℝ) := by rw [hN]; nlinarith
  have hb : 1 ≤ width L := Nat.le_floor (by exact_mod_cast h1)
  have hbN : (width L : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by linarith)
  have hlt : (L : ℝ) ^ (2 / 3 : ℝ) < width L + 1 := Nat.lt_floor_add_one _
  have hb' : (1 : ℝ) ≤ width L := by exact_mod_cast hb
  refine ⟨h1, hb, hbN, by linarith, ?_⟩
  have : (width L : ℝ) ≤ L := by
    refine hbN.trans ?_
    rw [hN]
    nlinarith [sq_nonneg ((L : ℝ) ^ (1 / 3 : ℝ))]
  exact_mod_cast this

/-! ### Displacements in a cell -/

lemma offset_near {L b : ℕ} {a e i j : ℤ} (hN : 1 ≤ (L : ℝ) ^ (2 / 3 : ℝ))
    (hb : (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ)) (hi : i ∈ Icc a (a + b)) (hj : j ∈ Icc e (e + b)) :
    |offset i L j - offset a L e| ≤ 1 := by
  have h1 : (a : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) ≤ a + b := by exact_mod_cast hi.2
  have h3 : (e : ℝ) ≤ j := by exact_mod_cast hj.1
  have h4 : (j : ℝ) ≤ e + b := by exact_mod_cast hj.2
  have hpos : 0 < (L : ℝ) ^ (2 / 3 : ℝ) := by linarith
  unfold offset
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> linarith

/-- The corner of cell number k. -/
lemma offset_corner {L : ℕ} (hL : 1 ≤ L) {a e k : ℤ}
    (hk : e - a = (L : ℤ) / 3 + k * width L) :
    |offset a L e| ≤ |(k : ℝ)| + 1 ∧ |(k : ℝ)| ≤ 2 * |offset a L e| + 2 := by
  obtain ⟨hN, hb, hbN, hNb, -⟩ := width_facts hL
  set N := (L : ℝ) ^ (2 / 3 : ℝ) with hNdef
  have hpos : 0 < N := by linarith
  have q1 : 3 * ((L : ℤ) / 3) ≤ L := by omega
  have q2 : (L : ℤ) ≤ 3 * ((L : ℤ) / 3) + 3 := by omega
  have q1' : 3 * (((L : ℤ) / 3 : ℤ) : ℝ) ≤ L := by exact_mod_cast q1
  have q2' : (L : ℝ) ≤ 3 * (((L : ℤ) / 3 : ℤ) : ℝ) + 3 := by exact_mod_cast q2
  have hk' : (e : ℝ) - a = (((L : ℤ) / 3 : ℤ) : ℝ) + k * width L := by exact_mod_cast hk
  have hx : offset a L e * N = ((((L : ℤ) / 3 : ℤ) : ℝ) - L / 3) + k * width L := by
    unfold offset
    rw [← hNdef, div_mul_cancel₀ _ hpos.ne']
    linarith
  have hr : |(((L : ℤ) / 3 : ℤ) : ℝ) - L / 3| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hxN : |offset a L e * N| = |offset a L e| * N := by rw [abs_mul, abs_of_pos hpos]
  have hkb : |(k : ℝ) * width L| = |(k : ℝ)| * width L := by
    rw [abs_mul, abs_of_nonneg (a := (width L : ℝ)) (Nat.cast_nonneg _)]
  have hk0 := abs_nonneg (k : ℝ)
  have hx0 := abs_nonneg (offset a L e)
  constructor
  · have h := abs_add_le ((((L : ℤ) / 3 : ℤ) : ℝ) - L / 3) (k * width L)
    rw [← hx, hxN, hkb] at h
    have h2 := mul_le_mul_of_nonneg_left hbN hk0
    refine le_of_mul_le_mul_right ?_ hpos
    linarith
  · have h := abs_sub (offset a L e * N) ((((L : ℤ) / 3 : ℤ) : ℝ) - L / 3)
    have h' : offset a L e * N - ((((L : ℤ) / 3 : ℤ) : ℝ) - L / 3) = k * width L := by
      rw [hx]; ring
    rw [h', hxN, hkb] at h
    have h2 := mul_le_mul_of_nonneg_left hNb hk0
    refine le_of_mul_le_mul_right ?_ hpos
    linarith

/-! ### The constants of the strip -/

/-- The constant of the strip in terms of those of the point tails and of the modulus. -/
def bound (c C M : ℝ) : ℝ := 10 * C + 40 * M + c + (2 * C + 8 * M) ^ 2 / c

lemma bound_ge {c C M : ℝ} (hc : 0 < c) :
    10 * C + 40 * M + c ≤ bound c C M := by
  have : 0 ≤ (2 * C + 8 * M) ^ 2 / c := by positivity
  unfold bound
  linarith

/-- A linear term is absorbed by a quarter of the parabola. -/
lemma absorb {c q a : ℝ} (hc : 0 < c) : q * a ≤ c / 4 * a ^ 2 + q ^ 2 / c := by
  have h : c / 4 * a ^ 2 + q ^ 2 / c - q * a = (c * a / 2 - q) ^ 2 / c := by
    field_simp
    ring
  have : 0 ≤ (c * a / 2 - q) ^ 2 / c := by positivity
  linarith

lemma upper_real {c C M u k x y : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hu : 1 ≤ u)
    (hk : k ≤ 2 * |x| + 2) (hxy : |y - x| ≤ 1) :
    -(c * x ^ 2) + C * (u + k) + 2 * (M * (k + 2 + (u + k))) ≤
      -(c / 4 * y ^ 2) + bound c C M * u := by
  have t1 : |x| ≤ |y| + 1 := by
    have := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at this
    linarith
  have t2 : |y| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have hx2 := sq_abs x
  have hy2 := sq_abs y
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have s : y ^ 2 ≤ 2 * x ^ 2 + 2 := by
    rw [← hx2, ← hy2]
    nlinarith [sq_nonneg (|x| - 1)]
  have k1 : (C + 4 * M) * k ≤ (C + 4 * M) * (2 * |y| + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ab := absorb (q := 2 * C + 8 * M) (a := |y|) hc
  rw [hy2] at ab
  have cs := mul_le_mul_of_nonneg_left s hc.le
  have hQ : 0 ≤ (2 * C + 8 * M) ^ 2 / c := by positivity
  have uC := mul_le_mul_of_nonneg_left hu hC.le
  have uM := mul_le_mul_of_nonneg_left hu hM.le
  have uc := mul_le_mul_of_nonneg_left hu hc.le
  have uQ := mul_le_mul_of_nonneg_left hu hQ
  unfold bound
  linarith

lemma lower_real {c C M u k x y : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hu : 1 ≤ u)
    (hk : k ≤ 2 * |x| + 2) (hxy : |y - x| ≤ 1) :
    -(bound c C M * y ^ 2 + bound c C M * u) ≤
      -(C * x ^ 2 + C * (u + k)) - 2 * (M * (k + 2 + (u + k))) := by
  have t1 : |x| ≤ |y| + 1 := by
    have := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at this
    linarith
  have hx2 := sq_abs x
  have hy2 := sq_abs y
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have s : x ^ 2 ≤ 2 * y ^ 2 + 2 := by
    rw [← hx2, ← hy2]
    nlinarith [sq_nonneg (|y| - 1)]
  have k1 : (C + 4 * M) * k ≤ (C + 4 * M) * (2 * |y| + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have y1 : |y| ≤ y ^ 2 + 1 := by
    rw [← hy2]
    nlinarith [sq_nonneg (|y| - 1)]
  have k2 : (2 * C + 8 * M) * |y| ≤ (2 * C + 8 * M) * (y ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left y1 (by positivity)
  have cs := mul_le_mul_of_nonneg_left s hC.le
  have B := bound_ge (C := C) (M := M) hc
  have B1 := mul_le_mul_of_nonneg_right B (sq_nonneg y)
  have B2 := mul_le_mul_of_nonneg_right B (by linarith : (0 : ℝ) ≤ u)
  have uC := mul_le_mul_of_nonneg_left hu hC.le
  have uM := mul_le_mul_of_nonneg_left hu hM.le
  have uc := mul_le_mul_of_nonneg_left hu hc.le
  have z1 := mul_nonneg hC.le (sq_nonneg y)
  have z2 := mul_nonneg hM.le (sq_nonneg y)
  have z3 := mul_nonneg hc.le (sq_nonneg y)
  linarith

/-! ### One pair and one cell, without probability -/

lemma inStrip_mono {c C C' u : ℝ} {w : Weights} {i l j : ℤ} {L : ℕ} (hu : 0 ≤ u) (hC : C ≤ C')
    (h : InStrip c C u w i l L j) : InStrip c C' u w i l L j := by
  have hS : 0 ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hC (sq_nonneg (offset i L j))
  have h2 := mul_le_mul_of_nonneg_right hC hu
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hS).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hS)⟩

/-- The point tail with the parameter u + η x², for η = c / (2C), gives the strip. -/
lemma inStrip_far {c C M u : ℝ} {w : Weights} {i l j : ℤ} {L : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hM : 0 < M) (hu : 1 ≤ u)
    (h : InStrip c C (u + c / (2 * C) * offset i L j ^ 2) w i l L j) :
    InStrip (c / 4) (bound c C M) u w i l L j := by
  have hS : 0 ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have e : C * (u + c / (2 * C) * offset i L j ^ 2) = C * u + c / 2 * offset i L j ^ 2 := by
    field_simp
  have B := bound_ge (C := C) (M := M) hc
  have z := sq_nonneg (offset i L j)
  have B1 := mul_le_mul_of_nonneg_right B z
  have B2 := mul_le_mul_of_nonneg_right B (by linarith : (0 : ℝ) ≤ u)
  have z1 := mul_nonneg hC.le z
  have z2 := mul_nonneg hM.le z
  have z3 := mul_nonneg hc.le z
  have z4 := mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ u)
  have z5 := mul_nonneg hM.le (by linarith : (0 : ℝ) ≤ u)
  have z6 := mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ u)
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hS).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hS)⟩

/-- A cell is bounded from its corner. -/
lemma cell_crossing (cross : Crossing) {w : Weights} {a e i j l : ℤ} {L b : ℕ} {D : ℝ}
    (r1 : a + b ≤ e) (r2 : e + b ≤ a + L) (hi : i ∈ Icc a (a + b)) (hj : j ∈ Icc e (e + b))
    (h1 : |centred w a l L j - centred w a l L e| ≤ D)
    (h2 : |centred w i l L e - centred w a l L e| ≤ D)
    (h3 : |centred w (a + b) l L j - centred w (a + b) l L e| ≤ D) :
    centred w a l L e - 2 * D ≤ centred w i l L j ∧
      centred w i l L j ≤ centred w a l L e + 2 * D := by
  obtain ⟨i1, i2⟩ := hi
  obtain ⟨j1, j2⟩ := hj
  have c1 := cross w a i l e j L i1 j1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have c2 := cross w i (a + b) l e j L i2 j1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rw [abs_le] at h1 h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- In the cone all pairs of a cell are reachable. -/
lemma cell_reach {L : ℕ} (hL : 1 ≤ L) {a e k : ℤ}
    (hk : e - a = (L : ℤ) / 3 + k * width L)
    (near : (|(k : ℝ)| + 2) * (L : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 12 * L) :
    a + width L ≤ e ∧ e + width L ≤ a + L := by
  obtain ⟨hN, -, hbN, -, -⟩ := width_facts hL
  have q1 : 3 * ((L : ℤ) / 3) ≤ L := by omega
  have q2 : (L : ℤ) ≤ 3 * ((L : ℤ) / 3) + 3 := by omega
  have q1' : 3 * (((L : ℤ) / 3 : ℤ) : ℝ) ≤ L := by exact_mod_cast q1
  have q2' : (L : ℝ) ≤ 3 * (((L : ℤ) / 3 : ℤ) : ℝ) + 3 := by exact_mod_cast q2
  have hk' : (e : ℝ) - a = (((L : ℤ) / 3 : ℤ) : ℝ) + k * width L := by exact_mod_cast hk
  have hkb : |(k : ℝ) * width L| ≤ |(k : ℝ)| * (L : ℝ) ^ (2 / 3 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (a := (width L : ℝ)) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hbN (abs_nonneg _)
  have hk0 := mul_nonneg (abs_nonneg (k : ℝ)) (by linarith : (0 : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ))
  rw [abs_le] at hkb
  constructor
  · have : (a : ℝ) + width L ≤ e := by linarith [hkb.1]
    exact_mod_cast this
  · have : (e : ℝ) + width L ≤ a + L := by linarith [hkb.2]
    exact_mod_cast this

/-! ### The two inputs on one probability space -/

/-- The point tails for given weights. -/
def PointAt {T : Type} [MeasurableSpace T] (μ : Measure T) (w : T → Weights) (c C : ℝ) : Prop :=
  ∀ (i l j : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → Reach i L j → 1 ≤ u →
    μ {τ | ¬ InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- The modulus in a cone for given weights. -/
def ConeAt {T : Type} [MeasurableSpace T] (μ : Measure T) (w : T → Weights) (C δ : ℝ) : Prop :=
  ∀ (l a e : ℤ) (L b : ℕ) (J u : ℝ), 1 ≤ L → 1 ≤ b →
    (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ J → 1 ≤ u → |offset a L e| ≤ J →
    J * (L : ℝ) ^ (2 / 3 : ℝ) ≤ δ * L →
    μ {τ | ∃ j j' : ℤ, Reach a L j ∧ Reach a L j' ∧ j ∈ Icc e (e + b) ∧ j' ∈ Icc e (e + b) ∧
      C * (J + u) * √b < |centred (w τ) a l L j - centred (w τ) a l L j'|}
        ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
    μ {τ | ∃ i i' : ℤ, Reach i L e ∧ Reach i' L e ∧ i ∈ Icc a (a + b) ∧ i' ∈ Icc a (a + b) ∧
      C * (J + u) * √b < |centred (w τ) i l L e - centred (w τ) i' l L e|}
        ≤ ENNReal.ofReal (C * Real.exp (-u))

section Probability

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {w : T → Weights}

lemma union_four {A E₁ E₂ E₃ E₄ : Set T} {C M x : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (h₁ : μ E₁ ≤ ENNReal.ofReal (C * x)) (h₂ : μ E₂ ≤ ENNReal.ofReal (M * x))
    (h₃ : μ E₃ ≤ ENNReal.ofReal (M * x)) (h₄ : μ E₄ ≤ ENNReal.ofReal (M * x))
    (sub : A ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) : μ A ≤ ENNReal.ofReal ((C + 3 * M) * x) := by
  have a1 : 0 ≤ C * x := mul_nonneg hC hx
  have a2 : 0 ≤ M * x := mul_nonneg hM hx
  calc μ A ≤ μ E₁ + (μ E₂ + (μ E₃ + μ E₄)) :=
        (measure_mono sub).trans <| (measure_union_le _ _).trans <| add_le_add le_rfl <|
          (measure_union_le _ _).trans <| add_le_add le_rfl (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C * x) + (ENNReal.ofReal (M * x) +
          (ENNReal.ofReal (M * x) + ENNReal.ofReal (M * x))) :=
        add_le_add h₁ (add_le_add h₂ (add_le_add h₃ h₄))
    _ = ENNReal.ofReal ((C + 3 * M) * x) := by
        rw [← ENNReal.ofReal_add a2 a2, ← ENNReal.ofReal_add a2 (add_nonneg a2 a2),
          ← ENNReal.ofReal_add a1 (add_nonneg a2 (add_nonneg a2 a2))]
        congr 1
        ring

/-- **One cell in the cone.** -/
lemma cell_tail (cross : Crossing) {c C M δ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hu : 1 ≤ u) (hP : PointAt μ w c C) (hW : ConeAt μ w M δ) {L : ℕ} (hL : 1 ≤ L) (l : ℤ)
    {a e k : ℤ} (hk : e - a = (L : ℤ) / 3 + k * width L)
    (near : (|(k : ℝ)| + 2) * (L : ℝ) ^ (2 / 3 : ℝ) ≤ min δ (1 / 12) * L) :
    μ {τ | ∃ i j : ℤ, i ∈ Icc a (a + width L) ∧ j ∈ Icc e (e + width L) ∧
      ¬ InStrip (c / 4) (bound c C M) u (w τ) i l L j}
        ≤ ENNReal.ofReal ((C + 3 * M) * Real.exp (-(u + |(k : ℝ)|))) := by
  obtain ⟨hN, hb, hbN, -, -⟩ := width_facts hL
  obtain ⟨hS, hNS, -⟩ := units hL
  obtain ⟨o1, o2⟩ := offset_corner hL hk
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have near1 := near.trans (mul_le_mul_of_nonneg_right (min_le_left δ (1 / 12)) hL0)
  have near2 := near.trans (mul_le_mul_of_nonneg_right (min_le_right δ (1 / 12)) hL0)
  obtain ⟨r1, r2⟩ := cell_reach hL hk near2
  have hk0 := abs_nonneg (k : ℝ)
  have hv : 1 ≤ u + |(k : ℝ)| := by linarith
  have hJ : 1 ≤ |(k : ℝ)| + 2 := by linarith
  have ia : a ∈ Icc a (a + (width L : ℤ)) := ⟨le_rfl, by omega⟩
  have ib : a + (width L : ℤ) ∈ Icc a (a + (width L : ℤ)) := ⟨by omega, le_rfl⟩
  have ie : e ∈ Icc e (e + (width L : ℤ)) := ⟨le_rfl, by omega⟩
  have o3 : |offset (a + width L) L e| ≤ |(k : ℝ)| + 2 := by
    have h := offset_near hN hbN ib ie
    have := abs_sub_abs_le_abs_sub (offset (a + width L) L e) (offset a L e)
    linarith
  have m1 := hW l a e L (width L) _ _ hL hb hbN hJ hv (by linarith) near1
  have m2 := (hW l (a + width L) e L (width L) _ _ hL hb hbN hJ hv o3 near1).1
  have p := hP a l e L _ hL ⟨by omega, by omega⟩ hv
  refine union_four hC.le hM.le (Real.exp_pos _).le p m1.1 m1.2 m2 ?_
  rintro τ ⟨i, j, hi, hj, hn⟩
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
  obtain ⟨n1, n2, n3, n4⟩ := hnot
  obtain ⟨i1, i2⟩ := id hi
  obtain ⟨j1, j2⟩ := id hj
  have h1 := le_of_not_gt fun h => n2
    ⟨j, e, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hj, ie, h⟩
  have h2 := le_of_not_gt fun h => n3
    ⟨i, a, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hi, ia, h⟩
  have h3 := le_of_not_gt fun h => n4
    ⟨j, e, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hj, ie, h⟩
  obtain ⟨g1, g2⟩ := cell_crossing cross r1 r2 hi hj h1 h2 h3
  have hS0 : 0 ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by linarith
  have hsq : √(width L : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hS0, by rw [← hNS]; exact hbN⟩
  have hD := mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ M * (|(k : ℝ)| + 2 + (u + |(k : ℝ)|)))
  have near' := offset_near hN hbN hi hj
  have up := mul_le_mul_of_nonneg_right (upper_real hc hC hM hu o2 near') hS0
  have lo := mul_le_mul_of_nonneg_right (lower_real hc hC hM hu o2 near') hS0
  obtain ⟨s1, s2⟩ := n1
  exact hn ⟨by linarith, by linarith⟩

/-! ### The pairs outside the cone -/

/-- The number of pairs is paid by the parabola. -/
lemma cube_exp {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) :
    x ^ 3 * Real.exp (-(κ * x)) ≤ 6 / κ ^ 3 := by
  have h := Real.pow_div_factorial_le_exp (κ * x) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- The constant for the pairs outside the cone. -/
def farBound (c C δ : ℝ) : ℝ :=
  6 * C * Real.exp (9 * (c / (2 * C))) * (6 / (c / (2 * C) * δ ^ 2 / 8) ^ 3)

/-- **All pairs outside the cone**, in a set of at most 6 L² pairs. -/
lemma far_tail {c C M δ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hδ : 0 < δ) (hu : 1 ≤ u)
    (hP : PointAt μ w c C) {L : ℕ} (hL : 1 ≤ L) (l : ℤ) (F : Finset (ℤ × ℤ))
    (hF : F.card ≤ 6 * L ^ 2) :
    μ {τ | ∃ p ∈ F, Reach p.1 L p.2 ∧
      δ * (L : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * |offset p.1 L p.2| + 6 ∧
      ¬ InStrip (c / 4) (bound c C M) u (w τ) p.1 l L p.2}
        ≤ ENNReal.ofReal (farBound c C δ * Real.exp (-u)) := by
  classical
  obtain ⟨hS, hNS, hS3⟩ := units hL
  set S := (L : ℝ) ^ (1 / 3 : ℝ) with hSdef
  set η := c / (2 * C) with hη
  have hη0 : 0 < η := by positivity
  set κ := η * δ ^ 2 / 8 with hκ
  have hκ0 : 0 < κ := by positivity
  set G := F.filter fun p => Reach p.1 L p.2 ∧ δ * S ≤ 2 * |offset p.1 L p.2| + 6
  set q := C * (Real.exp (-u) * Real.exp (9 * η) * Real.exp (-(κ * S ^ 2))) with hq
  have hq0 : 0 ≤ q := by positivity
  have one : ∀ p ∈ G, μ {τ | ¬ InStrip c C (u + η * offset p.1 L p.2 ^ 2) (w τ) p.1 l L p.2}
      ≤ ENNReal.ofReal q := by
    intro p hp
    obtain ⟨-, hr, hf⟩ := Finset.mem_filter.mp hp
    have hz : 0 ≤ η * offset p.1 L p.2 ^ 2 := by positivity
    refine (hP p.1 l p.2 L _ hL hr (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h0 : 0 ≤ δ * S := by positivity
    have h1 : (δ * S) ^ 2 ≤ (2 * |offset p.1 L p.2| + 6) ^ 2 := pow_le_pow_left₀ h0 hf 2
    have h2 := sq_abs (offset p.1 L p.2)
    have h3 : (δ * S) ^ 2 ≤ 8 * offset p.1 L p.2 ^ 2 + 72 := by
      nlinarith [sq_nonneg (|offset p.1 L p.2| - 3)]
    have h4 := mul_le_mul_of_nonneg_left h3 hη0.le
    have h5 : κ * S ^ 2 = η * (δ * S) ^ 2 / 8 := by rw [hκ]; ring
    rw [h5]
    linarith
  have sub : {τ | ∃ p ∈ F, Reach p.1 L p.2 ∧ δ * S ≤ 2 * |offset p.1 L p.2| + 6 ∧
      ¬ InStrip (c / 4) (bound c C M) u (w τ) p.1 l L p.2} ⊆
      ⋃ p ∈ G, {τ | ¬ InStrip c C (u + η * offset p.1 L p.2 ^ 2) (w τ) p.1 l L p.2} := by
    rintro τ ⟨p, hp, hr, hf, hn⟩
    exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hr, hf⟩))
      fun h => hn (inStrip_far hc hC hM hu h)
  have card : (G.card : ℝ) ≤ 6 * (S ^ 2) ^ 3 := by
    have h1 : (G.card : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hF
    have h2 : (S ^ 2) ^ 3 = (L : ℝ) ^ 2 := by rw [← hS3]; ring
    rwa [h2]
  calc _ ≤ ∑ p ∈ G, μ {τ | ¬ InStrip c C (u + η * offset p.1 L p.2 ^ 2) (w τ) p.1 l L p.2} :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ G.card • ENNReal.ofReal q := Finset.sum_le_card_nsmul _ _ _ one
    _ = ENNReal.ofReal (G.card * q) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (farBound c C δ * Real.exp (-u)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 := mul_le_mul_of_nonneg_right card hq0
        have k2 := mul_le_mul_of_nonneg_left (cube_exp hκ0 (sq_nonneg S))
          (by positivity : 0 ≤ 6 * C * Real.exp (9 * η) * Real.exp (-u))
        calc (G.card : ℝ) * q ≤ 6 * (S ^ 2) ^ 3 * q := k1
          _ = 6 * C * Real.exp (9 * η) * Real.exp (-u) *
                ((S ^ 2) ^ 3 * Real.exp (-(κ * S ^ 2))) := by rw [hq]; ring
          _ ≤ 6 * C * Real.exp (9 * η) * Real.exp (-u) * (6 / κ ^ 3) := k2
          _ = farBound c C δ * Real.exp (-u) := by unfold farBound; ring

/-! ### The sum over the cells -/

lemma summable_cells : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using Real.summable_exp_neg_nat
  · simpa using Real.summable_exp_neg_nat

/-- The constant of the probability. -/
def total (c C M δ : ℝ) : ℝ :=
  farBound c C δ + (C + 3 * M) * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)

/-- **The strip over a sequence of cells**, with the corners at the distances k. -/
lemma cells_tail (cross : Crossing) {c C M δ u : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hδ : 0 < δ) (hu : 1 ≤ u) (hP : PointAt μ w c C) (hW : ConeAt μ w M δ) {L : ℕ} (hL : 1 ≤ L)
    (l : ℤ) (F : Finset (ℤ × ℤ)) (hF : F.card ≤ 6 * L ^ 2) (A E : ℤ → ℤ)
    (hAE : ∀ k, E k - A k = (L : ℤ) / 3 + k * width L) :
    μ {τ | ∃ i j : ℤ, (i, j) ∈ F ∧ Reach i L j ∧
      (∃ k, i ∈ Icc (A k) (A k + width L) ∧ j ∈ Icc (E k) (E k + width L)) ∧
      ¬ InStrip (c / 4) (bound c C M) u (w τ) i l L j}
        ≤ ENNReal.ofReal (total c C M (min δ (1 / 12)) * Real.exp (-u)) := by
  obtain ⟨hN, hb, hbN, -, -⟩ := width_facts hL
  obtain ⟨hS, hNS, hS3⟩ := units hL
  have hd : 0 < min δ (1 / 12) := lt_min hδ (by norm_num)
  set d := min δ (1 / 12) with hddef
  let near : ℤ → Prop := fun k => (|(k : ℝ)| + 2) * (L : ℝ) ^ (2 / 3 : ℝ) ≤ d * L
  let cell : ℤ → Set T := fun k => {τ | near k ∧ ∃ i j : ℤ, i ∈ Icc (A k) (A k + width L) ∧
    j ∈ Icc (E k) (E k + width L) ∧ ¬ InStrip (c / 4) (bound c C M) u (w τ) i l L j}
  have hcell : ∀ k, μ (cell k) ≤
      ENNReal.ofReal ((C + 3 * M) * Real.exp (-u) * Real.exp (-|(k : ℝ)|)) := by
    intro k
    by_cases h : near k
    · have sub : cell k ⊆ {τ | ∃ i j : ℤ, i ∈ Icc (A k) (A k + width L) ∧
          j ∈ Icc (E k) (E k + width L) ∧
          ¬ InStrip (c / 4) (bound c C M) u (w τ) i l L j} := by
        rintro τ ⟨-, hτ⟩
        exact hτ
      refine (measure_mono sub).trans
        ((cell_tail cross hc hC hM hu hP hW hL l (hAE k) h).trans (le_of_eq ?_))
      rw [neg_add, Real.exp_add, mul_assoc]
    · have : cell k = ∅ := by
        ext τ
        simp [cell, h]
      rw [this, measure_empty]
      exact zero_le
  have hsum : μ (⋃ k, cell k) ≤
      ENNReal.ofReal ((C + 3 * M) * Real.exp (-u) * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hcell).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_cells.mul_left _), tsum_mul_left]
  have hfar := far_tail (M := M) hc hC hM hd hu hP hL l F hF
  have hs0 : 0 ≤ ∑' k : ℤ, Real.exp (-|(k : ℝ)|) := tsum_nonneg fun k => (Real.exp_pos _).le
  have hf0 : 0 ≤ farBound c C d * Real.exp (-u) := by
    unfold farBound
    positivity
  have key : ENNReal.ofReal (total c C M d * Real.exp (-u)) =
      ENNReal.ofReal (farBound c C d * Real.exp (-u)) +
        ENNReal.ofReal ((C + 3 * M) * Real.exp (-u) * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)) := by
    rw [← ENNReal.ofReal_add hf0 (by positivity)]
    congr 1
    unfold total
    ring
  rw [key]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hfar hsum))
  rintro τ ⟨i, j, hij, hr, ⟨k, hi, hj⟩, hn⟩
  by_cases h : near k
  · exact Or.inr (mem_iUnion.mpr ⟨k, h, i, j, hi, hj, hn⟩)
  · refine Or.inl ⟨(i, j), hij, hr, ?_, hn⟩
    have o2 := (offset_corner hL (hAE k)).2
    have o3 := offset_near hN hbN hi hj
    have o4 := abs_sub_abs_le_abs_sub (offset (A k) L (E k)) (offset i L j)
    rw [abs_sub_comm] at o4
    have h' : d * (L : ℝ) < (|(k : ℝ)| + 2) * (L : ℝ) ^ (2 / 3 : ℝ) := not_le.mp h
    have hS2 : 0 < ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    have h2 : d * (L : ℝ) ^ (1 / 3 : ℝ) < |(k : ℝ)| + 2 := by
      refine lt_of_mul_lt_mul_right ?_ hS2.le
      calc d * (L : ℝ) ^ (1 / 3 : ℝ) * ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 2
          = d * ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = d * L := by rw [hS3]
        _ < _ := by rw [← hNS]; exact h'
    simp only
    linarith

/-! ### The two families of cells -/

lemma card_pairs {L : ℕ} (hL : 1 ≤ L) (x y : ℤ) :
    (Finset.Icc x (x + width L) ×ˢ Finset.Icc y (y + (L + width L))).card ≤ 6 * L ^ 2 := by
  have hb := (width_facts hL).2.2.2.2
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (x + (width L : ℤ) + 1 - x).toNat = width L + 1 := by omega
  have h2 : (y + ((L : ℤ) + width L) + 1 - y).toNat = L + width L + 1 := by omega
  rw [h1, h2]
  calc (width L + 1) * (L + width L + 1) ≤ (2 * L) * (3 * L) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 6 * L ^ 2 := by ring

/-- A label in a cell of real width L^(2/3) lies in the closed cell of width ⌊L^(2/3)⌋. -/
lemma mem_cell {L : ℕ} {e j : ℤ} (h : (j : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ))) :
    j ∈ Icc e (e + width L) := by
  have h1 : e ≤ j := by exact_mod_cast h.1
  refine ⟨h1, ?_⟩
  have h2 : ((j - e).toNat : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := by
    have h3 : (((j - e).toNat : ℤ) : ℝ) = (j : ℝ) - e := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have h4 : ((j - e).toNat : ℝ) = (j : ℝ) - e := by exact_mod_cast h3
    rw [h4]
    linarith [h.2]
  have h5 : (j - e).toNat ≤ width L := Nat.le_floor h2
  omega

/-- Every label lies in one of the cells that start at z + k b. -/
lemma exists_cell {b : ℕ} (hb : 1 ≤ b) (z i : ℤ) :
    ∃ k : ℤ, i ∈ Icc (z + k * b) (z + k * b + b) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_add_mul_ediv (i - z) b
  have h2 := Int.emod_nonneg (i - z) hb'.ne'
  have h3 := Int.emod_lt_of_pos (i - z) hb'
  refine ⟨(i - z) / b, ?_, ?_⟩ <;> rw [mul_comm ((i - z) / (b : ℤ))] <;> linarith

end Probability

end StripCells

open StripCells in
/-- **The strip from the modulus in a cone.** The three premises are hypotheses. -/
theorem stripFromCone : StripFromCone := by
  rintro cross ⟨c, C, hc, hC, hP⟩ ⟨M, δ, hM, hδ, hW⟩
  set d := min δ (1 / 12)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hB : 0 < bound c C M := by
    have := bound_ge (C := C) (M := M) hc
    linarith
  have hs0 : 0 ≤ ∑' k : ℤ, Real.exp (-|(k : ℝ)|) := tsum_nonneg fun k => (Real.exp_pos _).le
  have hT : 0 ≤ total c C M d := by
    unfold total farBound
    positivity
  refine ⟨c / 4, bound c C M + total c C M d, by positivity, by linarith, ?_⟩
  intro T _ μ _ w hw l e L u hL hu
  have hP' : PointAt μ w c C := hP T μ w hw
  have hW' : ConeAt μ w M δ := hW T μ w hw
  have hb := (width_facts hL).2.1
  have hconst : ENNReal.ofReal (total c C M d * Real.exp (-u)) ≤
      ENNReal.ofReal ((bound c C M + total c C M d) * Real.exp (-u)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have up : ∀ {τ : T} {i j : ℤ},
      ¬ InStrip (c / 4) (bound c C M + total c C M d) u (w τ) i l L j →
      ¬ InStrip (c / 4) (bound c C M) u (w τ) i l L j :=
    fun h h' => h (inStrip_mono (by linarith) (by linarith) h')
  constructor
  · let F := (Finset.Icc e (e + width L) ×ˢ
      Finset.Icc (e - L) (e - L + (L + width L))).map (Equiv.prodComm ℤ ℤ).toEmbedding
    have hF : F.card ≤ 6 * L ^ 2 := by
      rw [Finset.card_map]
      exact card_pairs hL e (e - L)
    refine le_trans (measure_mono ?_) ((cells_tail cross hc hC hM hδ hu hP' hW' hL l F hF
      (fun k => e - (L : ℤ) / 3 + -k * width L) (fun _ => e) (fun k => by ring)).trans hconst)
    intro τ hτ
    simp only [mem_ofPred_eq, not_forall] at hτ
    obtain ⟨i, j, hr, hj, hn⟩ := hτ
    have hj' := mem_cell hj
    obtain ⟨k, hk⟩ := exists_cell hb (e - (L : ℤ) / 3) i
    refine ⟨i, j, ?_, hr, ⟨-k, by simpa using hk, hj'⟩, up hn⟩
    refine Finset.mem_map.mpr ⟨(j, i), ?_, rfl⟩
    obtain ⟨r1, r2⟩ := hr
    obtain ⟨j1, j2⟩ := hj'
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨j1, j2⟩,
      Finset.mem_Icc.mpr ⟨by simp only; omega, by simp only; omega⟩⟩
  · let F := Finset.Icc e (e + width L) ×ˢ Finset.Icc e (e + (L + width L))
    refine le_trans (measure_mono ?_) ((cells_tail cross hc hC hM hδ hu hP' hW' hL l F
      (card_pairs hL e e) (fun _ => e) (fun k => e + (L : ℤ) / 3 + k * width L)
      (fun k => by ring)).trans hconst)
    intro τ hτ
    simp only [mem_ofPred_eq, not_forall] at hτ
    obtain ⟨i, j, hr, hi, hn⟩ := hτ
    have hi' := mem_cell hi
    obtain ⟨k, hk⟩ := exists_cell hb (e + (L : ℤ) / 3) j
    refine ⟨i, j, ?_, hr, ⟨k, hi', hk⟩, up hn⟩
    obtain ⟨r1, r2⟩ := hr
    obtain ⟨i1, i2⟩ := hi'
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨i1, i2⟩,
      Finset.mem_Icc.mpr ⟨by simp only; omega, by simp only; omega⟩⟩

end Geo
end TetrominoDeposition.Goe
