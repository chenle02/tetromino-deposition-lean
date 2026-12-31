/-
Le Chen. Joins, stage J2 step 7 (b): the grids. Book, Chapter 16 (L:tt-join, all sites and
times).

Level j has time mesh h_j = (t/32) 8^{−j} and site mesh ⌈W_{h_j}⌉ (at least 1), down
to the last J with h_J ≥ C₂ (u + J)^{k₂}. For the first end at time a the level-j grid
time is a multiple of h_j in [a + h_j, a + 2h_j]; for the second end at time b, one in
[b − 2h_j, b − h_j); the grid site is the multiple of the mesh just below the site.
Successive levels at one end are separated by durations between 3h_j/4 and 2h_j.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Join

/-- The level time mesh h_j = (t/32) 8^{−j}. -/
def levelLen (t : ℝ) (j : ℕ) : ℝ := t / 32 / 8 ^ j

/-- The grid time above a: the multiple h(⌊a/h⌋ + 2) of h, in [a + h, a + 2h]. -/
def gridUp (h a : ℝ) : ℝ := h * ((⌊a / h⌋₊ : ℝ) + 2)

/-- The grid time below b: the multiple h(⌈b/h⌉ − 2) of h, in [b − 2h, b − h). -/
def gridDown (h b : ℝ) : ℝ := h * ((⌈b / h⌉ : ℝ) - 2)

/-- The site mesh at width W: ⌈W⌉, at least 1. -/
def siteMesh (W : ℝ) : ℤ := max 1 ⌈W⌉

/-- The grid site of mesh M just below x. -/
def gridSite (M x : ℤ) : ℤ := M * (x / M)

lemma levelLen_succ (t : ℝ) (j : ℕ) : levelLen t (j + 1) = levelLen t j / 8 := by
  unfold levelLen
  rw [pow_succ]
  field_simp

lemma gridUp_bounds {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    a + h ≤ gridUp h a ∧ gridUp h a ≤ a + 2 * h := by
  have h1 := Nat.floor_le (div_nonneg ha hh.le)
  have h2 := Nat.lt_floor_add_one (a / h)
  have e : h * (a / h) = a := by field_simp
  unfold gridUp
  constructor
  · nlinarith
  · nlinarith

lemma gridDown_bounds {h b : ℝ} (hh : 0 < h) :
    b - 2 * h ≤ gridDown h b ∧ gridDown h b < b - h := by
  have h1 := Int.le_ceil (b / h)
  have h2 := Int.ceil_lt_add_one (b / h)
  have e : h * (b / h) = b := by field_simp
  unfold gridDown
  constructor
  · nlinarith
  · nlinarith

lemma siteMesh_bounds (W : ℝ) (hW : 0 ≤ W) :
    1 ≤ siteMesh W ∧ (siteMesh W : ℝ) ≤ W + 1 := by
  refine ⟨le_max_left _ _, ?_⟩
  unfold siteMesh
  push_cast
  exact max_le (by linarith) (Int.ceil_lt_add_one W).le

lemma gridSite_near {M : ℤ} (hM : 0 < M) (x : ℤ) :
    0 ≤ x - gridSite M x ∧ x - gridSite M x < M := by
  unfold gridSite
  rw [← Int.emod_def]
  exact ⟨Int.emod_nonneg x hM.ne', Int.emod_lt_of_pos x hM⟩

/-- The last level: if level 0 fits (C₂ u^{k₂} ≤ t/32) there is a J with every level
j ≤ J fitting, h_j ≥ C₂ (u + j)^{k₂}, and level J + 1 not fitting. -/
lemma last_level {C₂ k₂ u t : ℝ} (hC₂ : 0 < C₂) (hk₂ : 0 ≤ k₂) (hu : 1 ≤ u)
    (h0 : C₂ * u ^ k₂ ≤ t / 32) :
    ∃ J : ℕ, (∀ j ≤ J, C₂ * (u + j) ^ k₂ ≤ levelLen t j) ∧
      levelLen t (J + 1) < C₂ * (u + (J + 1 : ℕ)) ^ k₂ := by
  classical
  have hex : ∃ j : ℕ, levelLen t j < C₂ * (u + j) ^ k₂ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t / 32 / C₂) (by norm_num : (1 : ℝ) < 8)
    refine ⟨j, ?_⟩
    have h8 : (0 : ℝ) < 8 ^ j := by positivity
    have hge : 1 ≤ (u + j) ^ k₂ :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) hk₂
    unfold levelLen
    rw [div_lt_iff₀ h8]
    rw [div_lt_iff₀ hC₂] at hj
    have hm := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ C₂ * 8 ^ j)
    nlinarith
  have hpos : 0 < Nat.find hex := by
    rw [Nat.pos_iff_ne_zero]
    intro he
    have hs := Nat.find_spec hex
    rw [he] at hs
    simp only [levelLen, pow_zero, div_one, Nat.cast_zero, add_zero] at hs
    linarith
  refine ⟨Nat.find hex - 1, fun j hj => not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact Nat.find_spec hex

/-- Successive levels at the first end: the level-j grid time lies 3h/4 to 2h above the
level-(j+1) one, h = h_j. -/
lemma up_gap {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    3 * h / 4 ≤ gridUp h a - gridUp (h / 8) a ∧ gridUp h a - gridUp (h / 8) a ≤ 2 * h := by
  have h1 := gridUp_bounds hh ha
  have h2 := gridUp_bounds (by positivity : 0 < h / 8) ha
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Successive levels at the second end: the level-(j+1) grid time lies 3h/4 to 2h above
the level-j one, h = h_j. -/
lemma down_gap {h b : ℝ} (hh : 0 < h) :
    3 * h / 4 ≤ gridDown (h / 8) b - gridDown h b ∧
      gridDown (h / 8) b - gridDown h b ≤ 2 * h := by
  have h1 := gridDown_bounds (b := b) hh
  have h2 := gridDown_bounds (b := b) (by positivity : 0 < h / 8)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end TetrominoDeposition.Ring.Join
