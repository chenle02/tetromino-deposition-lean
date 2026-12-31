/-
Le Chen. The join J5, the centres. Each cut has a nearest grid point at each radius, and
for radii far apart the smaller cylinder lies in the larger one. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsModelCountTarget
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Shells.Interior.ExitScale

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Shells.Variables (Scales radius)

/-- The nearest point of the grid at the radius r to the cut (t,x). -/
def nearest (S : Scales) (r t : ℝ) (x : ℤ) : ℤ × ℤ :=
  (round (t/(r/8)),round ((x:ℝ)/(⌈S.W r⌉:ℝ)))

lemma nearest_time (S : Scales) {r : ℝ} (hr : 0 < r) (t : ℝ) (x : ℤ) :
    |gridTime r (nearest S r t x) - t| ≤ r/16 := by
  have h := abs_sub_round (t/(r/8))
  have e : gridTime r (nearest S r t x) - t = -(t/(r/8) - round (t/(r/8))) * (r/8) := by
    unfold gridTime nearest
    field_simp
    ring
  rw [e,abs_mul,abs_neg,abs_of_pos (by linarith : 0 < r/8)]
  nlinarith

lemma nearest_site {S : Scales} {r : ℝ} (hW : 1 ≤ S.W r) (t : ℝ) (x : ℤ) :
    |(gridSite S r (nearest S r t x) : ℝ) - x| ≤ S.W r := by
  have hc : (⌈S.W r⌉:ℝ) < S.W r + 1 := Int.ceil_lt_add_one _
  have h0 : (0:ℝ) < ⌈S.W r⌉ := zero_lt_one.trans_le (hW.trans (Int.le_ceil _))
  have h := abs_sub_round ((x:ℝ)/(⌈S.W r⌉:ℝ))
  have e : (gridSite S r (nearest S r t x) : ℝ) - x =
      -((x:ℝ)/(⌈S.W r⌉:ℝ) - round ((x:ℝ)/(⌈S.W r⌉:ℝ))) * ⌈S.W r⌉ := by
    unfold gridSite nearest
    push_cast
    field_simp
    ring
  rw [e,abs_mul,abs_neg,abs_of_pos h0]
  nlinarith

/-- At a distance d of the dyadic indices both the radii and the widths differ by the factor A. -/
lemma far_scales {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) {A : ℝ} (hA : 1 ≤ A) :
    ∃ d : ℕ, 0 < d ∧ ∀ j' j : ℕ, S.t₀ ≤ radius j' → j' + d ≤ j →
      A * radius j' ≤ radius j ∧ A * S.W (radius j') ≤ S.W (radius j) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Interior.exit_ratio hS A)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A (one_lt_two : (1:ℝ) < 2)
  refine ⟨m+k+1,by omega,fun j' j h0 hj => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show j' ≤ j by omega)
  have hi : m+k+1 ≤ i := by omega
  have hr : 0 < radius j' := pow_pos two_pos _
  have e : radius (j'+i) = 2^i * radius j' := by unfold radius; rw [pow_add]; ring
  have h2 : A ≤ 2^i := hk.le.trans (pow_le_pow_right₀ one_le_two (by omega))
  have hmi : m ≤ 2^i := (Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (show m ≤ i by omega))
  have e2 : radius (j'+i) / ((2^i : ℕ) : ℝ) = radius j' := by
    rw [e]; push_cast; field_simp
  have h3 := hm (2^i) hmi (radius (j'+i)) (by rw [e2]; exact h0)
  rw [e2] at h3
  have hB := hS.pos _ hr
  rw [le_div_iff₀ hB] at h3
  refine ⟨by rw [e]; exact mul_le_mul_of_nonneg_right h2 hr.le,?_⟩
  change A * S.B (radius j')^2 ≤ S.B (radius (j'+i))^2
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ A-1))
    (sq_nonneg (S.B (radius j')))]

/-- The cylinders about the nearest grid points of one cut are nested. -/
theorem nearest_nested {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) {A : ℝ} (hA : 3 ≤ A) :
    ∃ d : ℕ, 0 < d ∧ ∀ j' j : ℕ, S.t₀ ≤ radius j' → 1 ≤ S.W (radius j') → j' + d ≤ j →
      A * radius j' ≤ radius j ∧ A * S.W (radius j') ≤ S.W (radius j) ∧
      ∀ (D t : ℝ) (x : ℤ), 2 ≤ D → (cylinders S D).In j' (nearest S (radius j') t x)
        j (nearest S (radius j) t x) := by
  obtain ⟨d,hd,h⟩ := far_scales hS (by linarith : 1 ≤ A)
  refine ⟨d,hd,fun j' j h0 hW hj => ⟨(h j' j h0 hj).1,(h j' j h0 hj).2,fun D t x hD => ?_⟩⟩
  obtain ⟨h1,h2⟩ := h j' j h0 hj
  have hr' : 0 < radius j' := pow_pos two_pos _
  have hr : 0 < radius j := pow_pos two_pos _
  have h3 : 3 * radius j' ≤ radius j := (mul_le_mul_of_nonneg_right hA hr'.le).trans h1
  have h4 : 3 * S.W (radius j') ≤ S.W (radius j) :=
    (mul_le_mul_of_nonneg_right hA (by linarith)).trans h2
  have t1 := abs_le.mp (nearest_time S hr' t x)
  have t2 := abs_le.mp (nearest_time S hr t x)
  refine ⟨?_,?_,fun i hi => ?_⟩
  · change gridTime _ _ - 6*_ ≤ gridTime _ _ - 6*_
    linarith
  · change gridTime _ _ + 6*_ ≤ gridTime _ _ + 6*_
    linarith
  · have s1 := abs_le.mp (nearest_site hW t x)
    have s2 := abs_le.mp (nearest_site (by linarith : 1 ≤ S.W (radius j)) t x)
    have hi' := abs_le.mp (show |(i:ℝ) - gridSite S (radius j') (nearest S (radius j') t x)| ≤
      D * S.W (radius j') from hi)
    have k : (D+1) * S.W (radius j') + S.W (radius j) ≤ D * S.W (radius j) := by nlinarith
    change |(i:ℝ) - gridSite S (radius j) (nearest S (radius j) t x)| ≤ D * S.W (radius j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Exchange
