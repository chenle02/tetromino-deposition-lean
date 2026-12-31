/- Le Chen. Maximal bounds for the geometric walk. The crossing argument is
Goe.Line.crossing. We use both signs, and subtract the exact tilted mean. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Bounds
public import TetrominoDeposition.Goe.Line.Maximal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

variable {p : ℝ} {n : ℕ}

def fluct (p : ℝ) (n : ℕ) (ω : Sample) (i : ℤ) : ℝ := H n ω i - i * drift p n

@[simp] lemma fluct_pin (p : ℝ) (n : ℕ) (ω : Sample) : fluct p n ω 0 = 0 := by
  simp [fluct]

private lemma upper (hn : m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4)
    (i : ℤ) (N : ℕ) (u : ℝ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1/40)
    {r : ℝ} (hr : |r| = 1) :
    law p {ω | ∃ k ≤ N, u < r * (fluct p n ω (i+k) - fluct p n ω i)} ≤
      ENNReal.ofReal (exp (N * (80 * l^2) - l*u)) := by
  let D := fun (k : ℕ) (ω : Sample) => r * (ω (n, i+k) - drift p n)
  have md (k) : Measurable (D k) := by unfold D; fun_prop
  have h := H_indep p n
  simp only [H_diff] at h
  have hd : iIndepFun D (law p) :=
    (h.precomp (g := fun k : ℕ => i + k) (by intro k j e; simpa using e)).comp
      (fun _ x => r * (x - drift p n)) (fun _ => by fun_prop)
  have single (k : ℕ) :
      Integrable (fun ω => exp (l * D k ω)) (law p) ∧
      mgf (D k) (law p) l ∈ Icc 1 (exp (80*l^2)) := by
    have hq : (l*r)^2 = l^2 := by rw [mul_pow, ← sq_abs r, hr, one_pow, mul_one]
    have hs := centered_mgf hn
      (show |l*r| ≤ 1/40 by rwa [abs_mul, hr, mul_one, abs_of_nonneg hl]) (i+k)
    rw [hq] at hs
    simpa only [D, mgf, mul_assoc] using hs
  have moments (s : Finset ℕ) :
      (∫⁻ ω, Line.expo l (∑ k ∈ s, D k ω) ∂law p) =
        ENNReal.ofReal (∏ k ∈ s, mgf (D k) (law p) l) := by
    have hi := hd.integrable_exp_mul_sum (t := l) md (s := s) (fun j _ => (single j).1)
    rw [← hd.mgf_sum md, mgf, ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun ω => (exp_pos _).le)]
    simp only [Finset.sum_apply, Line.expo]
  have hmax := Line.crossing (b := u) md hd hl N fun k _ => by
    rw [moments, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Finset.one_le_prod₀ fun j _ => (single j).2.1)
  have he (ω : Sample) (k : ℕ) :
      ∑ j ∈ Finset.range k, D j ω = r * (fluct p n ω (i+k) - fluct p n ω i) := by
    have eq (j : ℕ) : D j ω =
        r * fluct p n ω (i + (↑(j+1) : ℤ)) - r * fluct p n ω (i+j) := by
      unfold D fluct
      rw [← H_diff n ω (i+j), Nat.cast_succ, ← add_assoc i]
      push_cast
      ring
    simp_rw [eq]
    rw [Finset.sum_range_sub (fun j : ℕ => r * fluct p n ω (i+j))]
    simp [mul_sub]
  rw [moments] at hmax
  simp_rw [he] at hmax
  refine (ENNReal.mul_le_mul_iff_right
    (show Line.expo l u ≠ 0 from (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    ENNReal.ofReal_ne_top).mp (hmax.trans ?_)
  rw [Line.expo, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel,
    exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (Finset.prod_le_prod₀ (fun k _ => zero_le_one.trans (single k).2.1)
    (fun k _ => (single k).2.2)).trans (by simp)

theorem max_interval (hn : m (drift p n) ≤ 4 ∧ m (-drift p n) ≤ 4)
    (i : ℤ) (N : ℕ) (u : ℝ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1/40) :
    law p {ω | ∃ j ∈ Icc i (i+N), u < |fluct p n ω j - fluct p n ω i|} ≤
      ENNReal.ofReal (2 * exp (N * (80 * l^2) - l*u)) := by
  let A := fun r : ℝ =>
    {ω | ∃ k ≤ N, u < r * (fluct p n ω (i+k) - fluct p n ω i)}
  have hs : {ω | ∃ j ∈ Icc i (i+N), u < |fluct p n ω j - fluct p n ω i|} ⊆
      A 1 ∪ A (-1) := by
    rintro ω ⟨j,⟨h₀,h₁⟩,h⟩
    let k := (j-i).toNat
    have eq : j = i + (k:ℤ) := by unfold k; omega
    rw [eq] at h
    rcases lt_abs.mp h with h|h
    · exact Or.inl ⟨k,by omega,by simpa using h⟩
    · exact Or.inr ⟨k,by omega,by simpa using h⟩
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add (upper hn i N u hl hl' (r := 1) (by simp))
      (upper hn i N u hl hl' (r := -1) (by simp))))

end TetrominoDeposition.Goe.Geo.Tilt
