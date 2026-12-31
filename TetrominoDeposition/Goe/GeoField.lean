/-
Le Chen. T:goe-flat by the short route, step 1: the scaled passage, interpolated
between the lattice sites, and its oscillation. No probability.
-/
module

public import TetrominoDeposition.Goe.GeoLimitTarget
public import TetrominoDeposition.Goe.CompactGrid

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Function

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Interpolation in two variables -/

/-- One of the two integers next to t. -/
def Corner (t : ℝ) (i : ℤ) : Prop := i = ⌊t⌋ ∨ i = ⌊t⌋ + 1

lemma Corner.bounds {t : ℝ} {i : ℤ} (h : Corner t i) : t - 1 < i ∧ (i : ℝ) ≤ t + 1 := by
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  rcases h with rfl | rfl <;> push_cast <;> constructor <;> linarith

lemma oneLinear_near {g : ℤ → ℝ} {t c D : ℝ} (h : ∀ i, Corner t i → |g i - c| ≤ D) :
    |oneLinear g t - c| ≤ D := by
  have a := Int.fract_nonneg t
  have b : 0 ≤ 1 - Int.fract t := by linarith [Int.fract_lt_one t]
  have h₀ := abs_le.1 (h _ (.inl rfl))
  have h₁ := abs_le.1 (h _ (.inr rfl))
  rw [abs_le, oneLinear]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₀.1 b, mul_le_mul_of_nonneg_left h₀.2 b,
    mul_le_mul_of_nonneg_left h₁.1 a, mul_le_mul_of_nonneg_left h₁.2 a]

lemma oneLinear_int (g : ℤ → ℝ) (i : ℤ) : oneLinear g i = g i := by simp [oneLinear]

def twoLinear (G : ℤ → ℤ → ℝ) (s t : ℝ) : ℝ := oneLinear (fun i => oneLinear (G i) t) s

lemma twoLinear_near {G : ℤ → ℤ → ℝ} {s t c D : ℝ}
    (h : ∀ i j, Corner s i → Corner t j → |G i j - c| ≤ D) : |twoLinear G s t - c| ≤ D :=
  oneLinear_near fun i hi => oneLinear_near fun j hj => h i j hi hj

lemma twoLinear_osc {G : ℤ → ℤ → ℝ} {s t s' t' D : ℝ}
    (h : ∀ i i' j j', Corner s i → Corner s' i' → Corner t j → Corner t' j' →
      |G i j - G i' j'| ≤ D) : |twoLinear G s t - twoLinear G s' t'| ≤ D := by
  refine twoLinear_near fun i j hi hj => ?_
  rw [abs_sub_comm]
  refine twoLinear_near fun i' j' hi' hj' => ?_
  rw [abs_sub_comm]
  exact h i i' j j' hi hi' hj hj'

/-! ### From blocks to all close pairs -/

lemma block_pair {g : ℤ → ℝ} {c b Q : ℤ} {D : ℝ} (hb : 0 < b)
    (H : ∀ q ∈ Icc (-Q) Q, ∀ j j' : ℤ, |j - c| ≤ Q * b → |j' - c| ≤ Q * b →
      j ∈ Icc (c + q * b) (c + q * b + b) → j' ∈ Icc (c + q * b) (c + q * b + b) →
      |g j - g j'| ≤ D) {j j' : ℤ} (hj : |j - c| ≤ Q * b) (hj' : |j' - c| ≤ Q * b)
    (hd : |j - j'| ≤ b) : |g j - g j'| ≤ 2 * D := by
  wlog le : j ≤ j' generalizing j j'
  · rw [abs_sub_comm]
    exact this hj' hj (by rwa [abs_sub_comm]) (le_of_not_ge le)
  have h₁ := abs_le.1 hj
  have h₂ := abs_le.1 hj'
  have h₃ := abs_le.1 hd
  have e := Int.mul_ediv_add_emod (j - c) b
  have r₀ := Int.emod_nonneg (j - c) hb.ne'
  have r₁ := Int.emod_lt_of_pos (j - c) hb
  set q := (j - c) / b with hq
  have hq₁ : -Q ≤ q := by rw [hq, Int.le_ediv_iff_mul_le hb]; linarith
  have hq₂ : q ≤ Q := by
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_right (show Q + 1 ≤ q by omega) hb.le]
  have m : q * b = b * q := mul_comm _ _
  have in₁ : j ∈ Icc (c + q * b) (c + q * b + b) := ⟨by linarith, by linarith⟩
  have D₀ : 0 ≤ D := (abs_nonneg _).trans (H q ⟨hq₁, hq₂⟩ j j hj hj in₁ in₁)
  by_cases hc : j' ≤ c + q * b + b
  · linarith [H q ⟨hq₁, hq₂⟩ j j' hj hj' in₁ ⟨by linarith [in₁.1], hc⟩]
  · push Not at hc
    have hq₃ : q + 1 ≤ Q := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_right (show Q ≤ q by omega) hb.le]
    have hx : |c + q * b + b - c| ≤ Q * b := abs_le.2
      ⟨by linarith [in₁.2, h₁.1], by linarith⟩
    have e₁ : c + (q + 1) * b = c + q * b + b := by ring
    have k₁ := H q ⟨hq₁, hq₂⟩ j _ hj hx in₁ ⟨by linarith, le_rfl⟩
    have k₂ := H (q + 1) ⟨by omega, hq₃⟩ _ j' hx hj' ⟨e₁.le, by linarith⟩
      ⟨by linarith, by linarith [in₁.2]⟩
    linarith [abs_sub_le (g j) (g (c + q * b + b)) (g j')]

lemma lattice_osc {G : ℤ → ℤ → ℝ} {c b Q : ℤ} {D : ℝ} (hb : 0 < b)
    (H₁ : ∀ q ∈ Icc (-Q) Q, ∀ i j j' : ℤ, |i| ≤ Q * b → |j - c| ≤ Q * b → |j' - c| ≤ Q * b →
      j ∈ Icc (c + q * b) (c + q * b + b) → j' ∈ Icc (c + q * b) (c + q * b + b) →
      |G i j - G i j'| ≤ D)
    (H₂ : ∀ q ∈ Icc (-Q) Q, ∀ i i' j : ℤ, |i| ≤ Q * b → |i'| ≤ Q * b → |j - c| ≤ Q * b →
      i ∈ Icc (q * b) (q * b + b) → i' ∈ Icc (q * b) (q * b + b) → |G i j - G i' j| ≤ D)
    {i i' j j' : ℤ} (hi : |i| ≤ Q * b) (hi' : |i'| ≤ Q * b) (hj : |j - c| ≤ Q * b)
    (hj' : |j' - c| ≤ Q * b) (di : |i - i'| ≤ b) (dj : |j - j'| ≤ b) :
    |G i j - G i' j'| ≤ 4 * D := by
  have k₁ := block_pair (g := G i) hb (fun q hq j j' => H₁ q hq i j j' hi) hj hj' dj
  have k₂ := block_pair (g := fun i => G i j') (c := 0) (D := D) hb
    (fun q hq i i' a a' m m' => H₂ q hq i i' j' (by simpa using a) (by simpa using a') hj'
      (by simpa using m) (by simpa using m')) (by simpa using hi) (by simpa using hi') di
  linarith [abs_sub_le (G i j) (G i j') (G i' j')]

lemma field_osc {G : ℤ → ℤ → ℝ} {c b Q : ℤ} {D S s s' t t' : ℝ}
    (hG : ∀ i i' j j' : ℤ, |i| ≤ Q * b → |i'| ≤ Q * b → |j - c| ≤ Q * b → |j' - c| ≤ Q * b →
      |i - i'| ≤ b → |j - j'| ≤ b → |G i j - G i' j'| ≤ D)
    (hS : S + 1 ≤ Q * b) (hs : |s| ≤ S) (hs' : |s'| ≤ S) (ht : |t - c| ≤ S)
    (ht' : |t' - c| ≤ S) (ds : |s - s'| + 2 ≤ b) (dt : |t - t'| + 2 ≤ b) :
    |twoLinear G s t - twoLinear G s' t'| ≤ D := by
  have near {s d : ℝ} {i c : ℤ} (h : Corner s i) (hs : |s - c| ≤ S) : |i - c| ≤ Q * b := by
    have h₁ := h.bounds
    have h₂ := abs_le.1 hs
    have : |((i - c : ℤ) : ℝ)| ≤ ((Q * b : ℤ) : ℝ) := by
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this
  have close {s s' : ℝ} {i i' : ℤ} (h : Corner s i) (h' : Corner s' i')
      (d : |s - s'| + 2 ≤ b) : |i - i'| ≤ b := by
    have h₁ := h.bounds
    have h₂ := h'.bounds
    have h₃ := abs_le.1 (le_refl |s - s'|)
    have : |((i - i' : ℤ) : ℝ)| ≤ (b : ℝ) := by
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this
  refine twoLinear_osc fun i i' j j' hi hi' hj hj' => hG i i' j j' ?_ ?_ (near (d := 0) hj ht)
    (near (d := 0) hj' ht') (close hi hi' ds) (close hj hj' dt)
  · simpa using near (d := 0) (c := 0) hi (by simpa using hs)
  · simpa using near (d := 0) (c := 0) hi' (by simpa using hs')

/-- One value and one modulus bound a function on the square. -/
lemma bound_of_osc {F : ℝ → ℝ → ℝ} {R ρ r B : ℝ} (p : ℕ) (hp : 0 < p)
    (hpr : R ≤ p * ρ) (h₀ : |F 0 0| ≤ B)
    (h : ∀ x x' y y', |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R → |x - x'| ≤ ρ → |y - y'| ≤ ρ →
      |F x y - F x' y'| ≤ r) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : |F x y| ≤ B + p * r := by
  have p₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have inside {x : ℝ} (hx : |x| ≤ R) {q : ℕ} (hq : q ≤ p) : |q / p * x| ≤ R := by
    have : (q : ℝ) / p ≤ 1 := (div_le_one p₀).2 (by exact_mod_cast hq)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans hx
  have step {x : ℝ} (hx : |x| ≤ R) (q : ℕ) : |((q + 1 : ℕ) : ℝ) / p * x - q / p * x| ≤ ρ := by
    have e : ((q + 1 : ℕ) : ℝ) / p * x - q / p * x = x / p := by push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos p₀, div_le_iff₀ p₀]
    linarith
  have key : ∀ q : ℕ, q ≤ p → |F (q / p * x) (q / p * y)| ≤ B + q * r := by
    intro q
    induction q with
    | zero => intro _; simpa using h₀
    | succ q ih =>
      intro hq
      have k := h _ _ _ _ (inside hx hq) (inside hx (by omega : q ≤ p)) (inside hy hq)
        (inside hy (by omega : q ≤ p)) (step hx q) (step hy q)
      have i := ih (by omega)
      have t := abs_sub_abs_le_abs_sub (F (((q + 1 : ℕ) : ℝ) / p * x) (((q + 1 : ℕ) : ℝ) / p * y))
        (F (q / p * x) (q / p * y))
      push_cast at *
      linarith
  have := key p le_rfl
  rwa [div_self p₀.ne', one_mul, one_mul] at this

/-! ### The interpolated passage -/

lemma sigma_pos : 0 < sigma := by unfold sigma; positivity

lemma ell_pos : 0 < ell := by have := sigma_pos; unfold ell; positivity

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

/-- The number of sites in a unit of length. -/
def unit (m : ℕ) : ℝ := ell * (scale m : ℝ) ^ (2 / 3 : ℝ)

lemma unit_pos (m : ℕ) : 0 < unit m := by
  have := ell_pos
  have : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  unfold unit; positivity

/-- The scaled passage of duration h, interpolated between the lattice sites. -/
def cellField (h : ℝ) (m : ℕ) (w : Weights) (x y : ℝ) : ℝ :=
  twoLinear (scaled (scale m) w (levels h m)) (x * unit m) (y * unit m + levels h m / 3)

lemma cellField_continuous (h : ℝ) (m : ℕ) (w : Weights) :
    Continuous (uncurry (cellField h m w)) := by
  have h₁ (i : ℤ) : Continuous fun p : ℝ × ℝ =>
      oneLinear (scaled (scale m) w (levels h m) i) (p.2 * unit m + levels h m / 3) :=
    oneLinear_cont (g := fun j (_ : ℝ × ℝ) => scaled (scale m) w (levels h m) i j)
      (fun _ => continuous_const) (by fun_prop)
  exact oneLinear_cont (τ := fun p : ℝ × ℝ => p.1 * unit m) h₁ (by fun_prop)

lemma cellField_site (h : ℝ) (m : ℕ) (w : Weights) (i j : ℤ) :
    cellField h m w (site (scale m) 0 i) (site (scale m) (levels h m) j) =
      scaled (scale m) w (levels h m) i j := by
  have hu := (unit_pos m).ne'
  have e₁ : site (scale m) 0 i * unit m = i := by
    change ((i : ℝ) - ((0 : ℤ) : ℝ) / 3) / unit m * unit m = i
    rw [div_mul_cancel₀ _ hu]; simp
  have e₂ : site (scale m) (levels h m) j * unit m + levels h m / 3 = j := by
    change ((j : ℝ) - (((levels h m : ℕ) : ℤ) : ℝ) / 3) / unit m * unit m + levels h m / 3 = j
    rw [div_mul_cancel₀ _ hu]; push_cast; ring
  rw [cellField, e₁, e₂, twoLinear, oneLinear_int, oneLinear_int]

end Geo
end TetrominoDeposition.Goe
