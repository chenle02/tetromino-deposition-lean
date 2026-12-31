/-
Le Chen. Second part: the finitely many short lengths that the comparison
with common constants leaves out, and the numbers of the sticky scale. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Blocks.Near
public import TetrominoDeposition.Gaussian.CommonClosure

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix.Blocks

open Graphical (Profile)
open Gaussian (offered radius Walk SquaresBound increment squareError)

/-- An expected maximum over sites within r is near the largest offer: the error is at most the
sum of the first moments of the heights. -/
lemma offered_near {μ : Gaussian.Law} [IsProbabilityMeasure μ] {r : ℕ} {B : ℝ}
    (h : ∀ i ∈ radius r, Integrable (fun P : Profile ℝ => P i) μ ∧ ∫ P : Profile ℝ, |P i| ∂μ ≤ B)
    (I : Finset ℤ) (hI : I.Nonempty) (sub : I ⊆ radius r) (f : ℤ → ℝ) :
    Integrable (offered I hI f) μ ∧
      |(∫ P, offered I hI f P ∂μ) - I.sup' hI f| ≤ (2 * r + 1) * B := by
  have i0 : Integrable (offered I hI f) μ :=
    Gaussian.sup_integrable hI (z := fun i (P : Profile ℝ) => P i + f i)
      fun i hi => (h i (sub hi)).1.add (integrable_const _)
  refine ⟨i0, ?_⟩
  have point (P : Profile ℝ) : |offered I hI f P - I.sup' hI f| ≤ ∑ i ∈ radius r, |P i| := by
    have one (i : ℤ) (hi : i ∈ I) : |P i| ≤ ∑ i ∈ radius r, |P i| :=
      Finset.single_le_sum (f := fun i => |P i|) (fun _ _ => abs_nonneg _) (sub hi)
    rw [abs_le]
    constructor
    · obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' hI f
      have a : P j + f j ≤ offered I hI f P := Finset.le_sup' (fun i => P i + f i) hj
      have := (abs_le.1 (one j hj)).1
      rw [e]; linarith
    · rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun i hi => ?_
      have := (abs_le.1 (one i hi)).2
      have := Finset.le_sup' f hi
      linarith
  have is : Integrable (fun P : Profile ℝ => ∑ i ∈ radius r, |P i|) μ :=
    integrable_finsetSum _ fun i hi => (h i hi).1.abs
  have e : (∫ P, offered I hI f P ∂μ) - I.sup' hI f =
      ∫ P, (offered I hI f P - I.sup' hI f) ∂μ := by
    rw [integral_sub i0 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (i0.sub (integrable_const _)).abs is
    point).trans ?_)
  rw [integral_finsetSum _ fun i hi => (h i hi).1.abs]
  refine (Finset.sum_le_sum fun i hi => (h i hi).2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (radius r).card = 2 * r + 1 := by
    simp only [radius, Int.card_Icc]; omega
  rw [this]; push_cast; ring

/-- First moments of a walk within distance N of zero. -/
lemma walk_first {ξ : Gaussian.Law} [IsProbabilityMeasure ξ] {D hi : ℝ≥0} (w : Walk ξ D)
    (hD : D ≤ hi) {N : ℕ} (i : ℤ) (h : i ∈ radius N) :
    Integrable (fun P : Profile ℝ => P i) ξ ∧
      ∫ P : Profile ℝ, |P i| ∂ξ ≤ Real.sqrt N * ∫ z : ℝ, |z| ∂gaussianReal 0 hi := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 h
  refine ⟨(Gaussian.walk_mean w i).1, ?_⟩
  have up : (∫ z : ℝ, |z| ∂gaussianReal 0 D) ≤ ∫ z : ℝ, |z| ∂gaussianReal 0 hi := by
    simpa only [pow_one] using Gaussian.gauss_abs_mono hD 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left up (Real.sqrt_nonneg _))
  rcases le_total 0 i with p | p
  · have := (Gaussian.walk_segment_moment w (d := N) p (by omega) 1).2
    simp only [pow_one] at this
    refine (integral_congr_ae ?_).trans_le this
    filter_upwards [w.1] with P z
    rw [z, sub_zero]
  · have := (Gaussian.walk_segment_moment w (d := N) p (by omega) 1).2
    simp only [pow_one] at this
    refine (integral_congr_ae ?_).trans_le this
    filter_upwards [w.1] with P z
    rw [z, zero_sub, abs_neg]

/-- The average of m squares is never far from D in second norm, by the eighth moments. -/
lemma square_crude {μ : Gaussian.Law} [IsProbabilityMeasure μ] {K : ℝ} {D : ℝ≥0} {l m : ℕ}
    (hm : 1 ≤ m) (x : ℤ) (h : ∀ j : ℕ, Integrable (fun P => |increment l x j P| ^ 8) μ ∧
      ∫ P, |increment l x j P| ^ 8 ∂μ ≤ K) :
    Integrable (squareError D l m x) μ ∧
      ∫ P, squareError D l m x P ∂μ ≤ 2 * (1 + K) + 2 * D ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  let R (P : Profile ℝ) : ℝ := 2 * ((∑ j ∈ Finset.range m, (1 + |increment l x j P| ^ 8)) / m) +
    2 * (D:ℝ) ^ 2
  have is : Integrable (fun P : Profile ℝ => ∑ j ∈ Finset.range m,
      (1 + |increment l x j P| ^ 8)) μ :=
    integrable_finsetSum _ fun j _ => (integrable_const _).add (h j).1
  have iR : Integrable R μ := ((is.div_const _).const_mul 2).add (integrable_const _)
  have le (P : Profile ℝ) : squareError D l m x P ≤ R P := by
    set S := ∑ j ∈ Finset.range m, increment l x j P ^ 2 with hS
    have a : S ^ 2 ≤ m * ∑ j ∈ Finset.range m, (increment l x j P ^ 2) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1:ℝ))
        fun j => increment l x j P ^ 2
      simpa using this
    have b : ∑ j ∈ Finset.range m, (increment l x j P ^ 2) ^ 2 ≤
        ∑ j ∈ Finset.range m, (1 + |increment l x j P| ^ 8) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have : |increment l x j P| ^ 8 = ((increment l x j P ^ 2) ^ 2) ^ 2 := by
        rw [← sq_abs (increment l x j P)]; ring
      rw [this]; nlinarith [sq_nonneg ((increment l x j P ^ 2) ^ 2 - 1)]
    have c : (S / m) ^ 2 ≤ (∑ j ∈ Finset.range m, (1 + |increment l x j P| ^ 8)) / m := by
      rw [div_pow, div_le_div_iff₀ (by positivity) m0]
      nlinarith [mul_le_mul_of_nonneg_left b (mul_pos m0 m0).le]
    change (S / m - D) ^ 2 ≤ _
    simp only [R]
    nlinarith [sq_nonneg (S / m + D)]
  have ms : Measurable (squareError D l m x) := by
    unfold squareError increment; fun_prop
  have i : Integrable (squareError D l m x) μ :=
    iR.mono' ms.aestronglyMeasurable (.of_forall fun P => by
      rw [Real.norm_of_nonneg (show 0 ≤ squareError D l m x P from sq_nonneg _)]; exact le P)
  refine ⟨i, (integral_mono i iR le).trans ?_⟩
  simp only [R]
  rw [integral_add ((is.div_const _).const_mul 2) (integrable_const _), integral_const_mul,
    integral_div, integral_const, probReal_univ, one_smul]
  have sum : ∫ P, ∑ j ∈ Finset.range m, (1 + |increment l x j P| ^ 8) ∂μ =
      ∑ j ∈ Finset.range m, ∫ P, (1 + |increment l x j P| ^ 8) ∂μ :=
    integral_finsetSum _ fun j _ => (integrable_const _).add (h j).1
  rw [sum]
  have t : ∑ j ∈ Finset.range m, ∫ P, (1 + |increment l x j P| ^ 8) ∂μ ≤ m * (1 + K) := by
    refine (Finset.sum_le_sum (g := fun _ => 1 + K) fun j _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [integral_add (integrable_const _) (h j).1, integral_const, probReal_univ, one_smul]
    linarith [(h j).2]
  have : (∑ j ∈ Finset.range m, ∫ P, (1 + |increment l x j P| ^ 8) ∂μ) / m ≤ 1 + K := by
    rw [div_le_iff₀ m0]; linarith
  linarith

/-- The averages of squares from a first length on give them from length one, with a constant that
depends on that length, the bound for D and the eighth moments alone. -/
lemma squares_all {β Q K : ℝ} {n₁ : ℕ} {hi : ℝ≥0} (hβ : β ≤ 1) (hK : 0 < K) {μ : Gaussian.Law}
    [IsProbabilityMeasure μ] {D : ℝ≥0} (hD : D ≤ hi) (h : SquaresBound μ D β Q n₁)
    (h8 : ∀ (l : ℕ) (x : ℤ), 1 ≤ l → ∀ j : ℕ, Integrable (fun P => |increment l x j P| ^ 8) μ ∧
      ∫ P, |increment l x j P| ^ 8 ∂μ ≤ K) :
    SquaresBound μ D β
      (max Q ((2 * (1 + K) + 2 * (hi:ℝ) ^ 2) * ((n₁:ℝ) + 1) ^ ((1:ℝ)/28))) 1 := by
  intro n hn l h' m
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 1 ≤ l := by
    refine Nat.le_floor ?_
    have := Real.one_le_rpow n1 (by linarith : 0 ≤ 1 - β)
    push_cast; linarith
  have l1R : (1:ℝ) ≤ l := by exact_mod_cast l1
  have h0 : 0 < h' := div_pos (by linarith) n0
  have m1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos h0 _)
  have mR : (1:ℝ) ≤ m := by exact_mod_cast m1
  have mp : (0:ℝ) ≤ (m:ℝ) ^ (-(1:ℝ)/28) := by positivity
  refine ⟨l1, m1, fun x => ?_⟩
  rcases le_or_gt n₁ n with c | c
  · obtain ⟨-, -, a⟩ := h n c
    exact ⟨(a x).1, (a x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) mp)⟩
  · obtain ⟨i, b⟩ := square_crude (D := D) m1 x (h8 l x l1)
    refine ⟨i, b.trans ?_⟩
    have mn : m ≤ n := by
      refine Nat.ceil_le.2 ?_
      have a : (1:ℝ) / n ≤ h' := div_le_div_of_nonneg_right l1R n0.le
      calc h' ^ (-(1:ℝ)/2) ≤ (1 / (n:ℝ)) ^ (-(1:ℝ)/2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) a (by norm_num)
        _ = (n:ℝ) ^ ((1:ℝ)/2) := by
            rw [one_div, Real.inv_rpow n0.le, ← Real.rpow_neg n0.le]; norm_num
        _ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
        _ = n := Real.rpow_one _
    have mN : (m:ℝ) ≤ (n₁:ℝ) + 1 := by
      have : (m:ℝ) ≤ n₁ := by exact_mod_cast mn.trans c.le
      linarith
    have k : 1 ≤ ((n₁:ℝ) + 1) ^ ((1:ℝ)/28) * (m:ℝ) ^ (-(1:ℝ)/28) := by
      rw [neg_div, Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        one_mul]
      exact Real.rpow_le_rpow (by linarith) mN (by norm_num)
    have d : (D:ℝ) ^ 2 ≤ (hi:ℝ) ^ 2 := pow_le_pow_left₀ D.2 (NNReal.coe_le_coe.2 hD) 2
    have pos : 0 ≤ 2 * (1 + K) + 2 * (hi:ℝ) ^ 2 := by positivity
    calc _ ≤ (2 * (1 + K) + 2 * (hi:ℝ) ^ 2) * 1 := by linarith
      _ ≤ (2 * (1 + K) + 2 * (hi:ℝ) ^ 2) *
          (((n₁:ℝ) + 1) ^ ((1:ℝ)/28) * (m:ℝ) ^ (-(1:ℝ)/28)) := mul_le_mul_of_nonneg_left k pos
      _ = ((2 * (1 + K) + 2 * (hi:ℝ) ^ 2) * ((n₁:ℝ) + 1) ^ ((1:ℝ)/28)) *
          (m:ℝ) ^ (-(1:ℝ)/28) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) mp

/-- E:mix-35 from the bound at the length r = ⌈s^γ A²⌉, with γ = 2qρ. -/
lemma sticky_numbers {c q ρ s A : ℝ} (hc : 0 < c) (hq : 0 < q) (hρ : 0 < ρ) (hs : 1 ≤ s)
    (hA : 1 ≤ A) (h : c * s ^ q ≤ A) :
    let r := ⌈s ^ (2*q*ρ) * A ^ 2⌉₊
    1 ≤ r ∧ s ^ (2*q*ρ) * A ^ 2 ≤ r ∧
      Real.sqrt r * (r:ℝ) ^ (-ρ) ≤ Real.sqrt 2 * c ^ (-(2*ρ)) * A * s ^ (-(q*ρ)) := by
  intro r
  have s0 : 0 < s := by linarith
  have A0 : 0 < A := by linarith
  have g1 : 1 ≤ s ^ (2*q*ρ) := Real.one_le_rpow hs (by positivity)
  have A1 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  set x := s ^ (2*q*ρ) * A ^ 2 with hx
  have x1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le g1 A1
  have xr : x ≤ r := Nat.le_ceil x
  have r2 : (r:ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  have r1 : 1 ≤ r := Nat.one_le_ceil_iff.2 (by linarith)
  refine ⟨r1, xr, ?_⟩
  have a : Real.sqrt r ≤ Real.sqrt 2 * (s ^ (q*ρ) * A) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, ← Real.rpow_natCast (s ^ (q*ρ)),
      ← Real.rpow_mul s0.le]
    refine r2.trans_eq ?_
    rw [hx]; congr 3; push_cast; ring
  have b : (r:ℝ) ^ (-ρ) ≤ c ^ (-(2*ρ)) * s ^ (-(2*(q*ρ))) := by
    calc (r:ℝ) ^ (-ρ) ≤ ((c * s ^ q) ^ (2:ℝ)) ^ (-ρ) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          rw [Real.rpow_two]
          exact (pow_le_pow_left₀ (by positivity) h 2).trans
            ((le_mul_of_one_le_left (by positivity) g1).trans xr)
      _ = _ := by
          rw [← Real.rpow_mul (by positivity), Real.mul_rpow hc.le (by positivity),
            ← Real.rpow_mul s0.le]
          congr 2 <;> ring
  calc _ ≤ (Real.sqrt 2 * (s ^ (q*ρ) * A)) * (c ^ (-(2*ρ)) * s ^ (-(2*(q*ρ)))) :=
        mul_le_mul a b (by positivity) (by positivity)
    _ = Real.sqrt 2 * c ^ (-(2*ρ)) * A * (s ^ (q*ρ) * s ^ (-(2*(q*ρ)))) := by ring
    _ = _ := by rw [← Real.rpow_add s0]; congr 2; ring

end TetrominoDeposition.Mix.Blocks
