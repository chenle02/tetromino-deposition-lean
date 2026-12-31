/- Le Chen. An envelope simultaneous in all lattice sites. The geometric summation follows
Goe/Line/Growth.lean. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Curve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {p u : ℝ} {n : ℕ}

private def region (n k : ℕ) := ⌊width n * k⌋₊

private def bad (p : ℝ) (n : ℕ) (u : ℝ) (k : ℕ) : Set Sample :=
  {s | ∃ j ∈ Icc (-(region n k : ℤ)) (-(region n k : ℤ) + ↑(2 * region n k)),
    height n * (u + 20*k) < |fluct p n s j - fluct p n s (-(region n k : ℤ))|}

private lemma block_cost (h : m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4)
    (hh : 40 ≤ height n) (hw : 0 < width n) (u : ℝ) (k : ℕ) :
    law p (bad p n u k) ≤ ENNReal.ofReal (2 * exp (-u) * (1/2)^k) := by
  have hp : 0 < height n := by linarith
  refine (max_interval h (-(region n k : ℤ)) (2*region n k) (height n * (u + 20*k))
    (l := 1 / height n) (by positivity) (one_div_le_one_div_of_le (by norm_num) hh)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have ht : ((2*region n k:ℕ):ℝ)*(80*(1/height n)^2) ≤ 19 * k := by
    push_cast
    field_simp
    rw [units]
    unfold region
    nlinarith [Nat.floor_le (show 0 ≤ width n * k by positivity)]
  rw [one_div] at ht
  rw [one_div, inv_mul_cancel_left₀ hp.ne']
  calc
    _ ≤ 2 * exp (-u + k*(-1)) := by gcongr; linarith
    _ = 2 * exp (-u) * exp (-1)^k := by rw [exp_add, exp_natCast_mul, mul_assoc]
    _ ≤ _ := by
      have ht : exp (-1) ≤ 1/2 := by
        rw [exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1:ℝ)])
      gcongr

private lemma envelope (hn : 0 < n) (hu : 1 ≤ u) {s : Sample} (good : s ∉ ⋃ k, bad p n u k)
    (i : ℤ) : |scaledH n s i| ≤ (42 + |p|) * (u + |site n 0 i|) := by
  have hw := width_pos hn
  have hh := height_pos hn
  let x := (i:ℝ) / width n
  let k := ⌈|x|⌉₊
  have hi : |i| ≤ (region n k : ℤ) := by
    have t : |(i:ℝ)| ≤ width n * k := by
      rw [mul_comm, ← div_le_iff₀ hw, ← abs_of_pos hw, ← abs_div]
      exact Nat.le_ceil _
    have e : i.natAbs ≤ region n k := Nat.le_floor (by simpa using t)
    simpa only [Int.natCast_natAbs] using (show (i.natAbs:ℤ) ≤ region n k by exact_mod_cast e)
  have g (j : ℤ) (hj : |j| ≤ (region n k : ℤ)) :
      |fluct p n s j - fluct p n s (-(region n k : ℤ))| ≤ height n * (u + 20*k) := by
    apply le_of_not_gt
    intro h
    obtain ⟨_,_⟩ := abs_le.mp hj
    apply good
    exact mem_iUnion.mpr ⟨k,j,⟨by omega,by omega⟩,h⟩
  have g₀ := g 0 (by simp)
  rw [fluct_pin, zero_sub, abs_neg] at g₀
  have gl : |fluct p n s i| ≤ height n * (u + 20*k) + height n * (u + 20*k) :=
    (abs_sub_le _ _ _ |>.trans (add_le_add (g i hi) (by simpa using g₀)) :
      |fluct p n s i - 0| ≤ _) |> (by simpa using ·)
  have e : scaledH n s i = fluct p n s i / height n + p*x := by
    unfold scaledH fluct x
    field_simp
    nlinarith [congrArg (fun r : ℝ => i*r) (drift_scaled p hn)]
  rw [e,show site n 0 i = x by simp [site,x,width]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hh, ← le_sub_iff_add_le, div_le_iff₀ hh]
  have h₁ : (k:ℝ) ≤ |x| + 1 := (Nat.ceil_lt_add_one (abs_nonneg x)).le
  exact gl.trans (by
    rw [← mul_add, mul_comm _ (height n)]
    apply mul_le_mul_of_nonneg_left _ hh.le
    nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg p) (show 0 ≤ u by linarith)])

lemma linear_bound (p : ℝ) : ∀ᶠ n in atTop, ∀ u : ℝ, 1 ≤ u →
    law p {s | ¬ ∀ i, |scaledH n s i| ≤ (42 + |p|) * (u + |site n 0 i|)} ≤
      ENNReal.ofReal (4 * exp (-u)) := by
  filter_upwards [neighborhood p, height_top.eventually (eventually_ge_atTop 40),
    eventually_gt_atTop 0] with n h hh hn
  intro u hu
  have t := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (2*exp (-u))
  refine (measure_mono (t := ⋃ k, bad p n u k) ?_).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum (block_cost h hh (width_pos hn) u)).trans ?_))
  · exact fun s hs => by_contra fun g => hs (envelope hn hu g)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) t, tsum_mul_left,
      tsum_geometric_two]
    apply le_of_eq; congr 1; ring

end TetrominoDeposition.Goe.Geo.Tilt
