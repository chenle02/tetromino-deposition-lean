/-
Le Chen. The sum over the failed tests, from the statement for one test.
Each test is paid at its own radius. The tests at the radii below 2^l are at most a power of 2^l
in number, and half of the exponential pays for them.
-/
module

public import TetrominoDeposition.Mix.FailedTestsTarget
public import TetrominoDeposition.Cell.ContactChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- A power of the radius is paid by the exponential. -/
lemma radius_paid {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℕ, ((2:ℝ) ^ l) ^ k * Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * s)) ≤ M := by
  have up : Tendsto (fun l : ℕ => (2:ℝ) ^ ((l:ℝ) * s)) atTop atTop := by
    have e : (fun l : ℕ => (2:ℝ) ^ ((l:ℝ) * s)) = fun l : ℕ => ((2:ℝ) ^ s) ^ l := by
      funext l
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e]
    exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hs)
  obtain ⟨M,hM⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k/s) c hc).comp
    up).bddAbove_range
  refine ⟨max M 0,le_max_right _ _,fun l => le_trans (le_of_eq ?_)
    ((hM (mem_range_self l)).trans (le_max_left _ _))⟩
  have e : ((2:ℝ) ^ ((l:ℝ) * s)) ^ ((k:ℝ)/s) = ((2:ℝ) ^ l) ^ k := by
    rw [← Real.rpow_mul (by norm_num), show (l:ℝ) * s * (k/s) = ((l*k : ℕ) : ℝ) by
      push_cast; field_simp, Real.rpow_natCast, pow_mul]
  simp only [Function.comp_apply, e]

/-- A larger allowance keeps the contact. -/
lemma touches_le {S : Type*} [MeasurableSpace S] (X : Diagram S) (T r : ℝ) (m : ℕ) (a : ℤ)
    {h h' : ℝ} (hh : h ≤ h') : touches X T r m a h ⊆ touches X T r m a h' :=
  fun _ hω =>
    Cell.ContactChange.contact_mono (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)) hω

/-- The powers below l add up to at most the next power. -/
lemma sum_radii (n l : ℕ) : ∑ L ∈ Finset.range l, ((2:ℝ) ^ L) ^ n ≤ ((2:ℝ) ^ l) ^ (n+1) := by
  have h₁ : ∀ L ∈ Finset.range l, ((2:ℝ) ^ L) ^ n ≤ ((2:ℝ) ^ l) ^ n := fun L hL =>
    pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hL).le) n
  have h₂ : (l:ℝ) ≤ 2 ^ l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  calc _ ≤ (l:ℝ) * ((2:ℝ) ^ l) ^ n := by simpa using Finset.sum_le_card_nsmul _ _ _ h₁
    _ ≤ 2 ^ l * ((2:ℝ) ^ l) ^ n := by gcongr
    _ = _ := by ring

/-- The sum over the radii L of the tests, for abstract weights g of the contacts: e l is the price
at the radius 2^l and N L bounds the number of tests at the radius 2^L. -/
lemma sum_paid (N p e g E : ℕ → ℝ≥0∞) (A B : ℝ≥0∞)
    (first : ∀ L, N L * p L ≤ B * E L)
    (later : ∀ l, (∑ L ∈ Finset.range l, N L) * (A * e l) ≤ B * E l) :
    ∑' L, N L * (p L * g L + A * ∑' l, if L < l then e l * g l else 0) ≤
      2 * B * ∑' l, E l * g l := by
  have h₁ : ∑' L, N L * (p L * g L) ≤ B * ∑' l, E l * g l := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun L => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left (first L) _
  have h₂ : ∑' L, N L * (A * ∑' l, if L < l then e l * g l else 0) ≤ B * ∑' l, E l * g l := by
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_le_tsum fun l => ?_
    rw [tsum_eq_sum (s := Finset.range l) fun L hL => by
      rw [ite_eq_right (by simpa using hL)]; simp]
    calc _ = (∑ L ∈ Finset.range l, N L) * (A * e l) * g l := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [ite_eq_left (Finset.mem_range.mp hL)]; ring
      _ ≤ B * E l * g l := mul_le_mul_left (later l) _
      _ = _ := by ring
  simp only [mul_add]
  rw [tsum_add]
  calc _ ≤ B * ∑' l, E l * g l + B * ∑' l, E l * g l := add_le_add h₁ h₂
    _ = _ := by ring

/-- **The sum over the failed tests**, from the statement for one test. -/
theorem failedTestsSupply.{v} : FailedTestsSupply.{v} := by
  intro one om hom hom' ρ K c₀ n hρ hK hc₀
  obtain ⟨A₁,D₁,c₁,hA₁,hD₁,hc₁,one⟩ := one om hom hom'
  have hs : 0 < 1 - om := by linarith
  set c := min c₀ c₁ / 2 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨M,hM,paid⟩ := radius_paid hs hc (n+1)
  set y : ℕ → ℝ := fun l => (2:ℝ) ^ ((l:ℝ) * (1 - om)) with hy
  have y0 : ∀ l, 0 ≤ y l := fun l => by positivity
  have half : ∀ (b : ℝ), 2 * c ≤ b → ∀ l, ((2:ℝ) ^ l) ^ (n+1) * Real.exp (-b * y l) ≤
      M * Real.exp (-c * y l) := by
    intro b hb l
    have : Real.exp (-b * y l) ≤ Real.exp (-c * y l) * Real.exp (-c * y l) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hb (y0 l)])
    calc _ ≤ ((2:ℝ) ^ l) ^ (n+1) * (Real.exp (-c * y l) * Real.exp (-c * y l)) := by gcongr
      _ = ((2:ℝ) ^ l) ^ (n+1) * Real.exp (-c * y l) * Real.exp (-c * y l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (paid l) (Real.exp_nonneg _)
  have hb₀ : 2 * c ≤ c₀ := by rw [hcdef]; linarith [min_le_left c₀ c₁]
  have hb₁ : 2 * c ≤ c₁ := by rw [hcdef]; linarith [min_le_right c₀ c₁]
  set B : ℝ := A₁ * K * M * (K + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set D : ℝ := 1/ρ + D₁ with hD
  refine ⟨2 * B + 1,D,c,by linarith,by have : 0 < 1/ρ := by positivity
                                       linarith,hc,?_⟩
  intro S _ X T r hr hrT m hm a h hh ι I x v near number F meas small
  set g : ℕ → ℝ≥0∞ := fun l => if h ≤ D * 2 ^ l then X.law (touches X T r m a (D * 2 ^ l)) else 0
    with hg
  have weight : ∀ L l : ℕ, L ≤ l → ρ * h ≤ 2 ^ L →
      X.law (touches X T r m a (h + D₁ * 2 ^ l)) ≤ g l := by
    intro L l hl hL
    have h₁ : (2:ℝ) ^ L ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    have h₂ : h ≤ 1/ρ * 2 ^ l := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hρ]; linarith
    have h₃ : 0 ≤ D₁ * (2:ℝ) ^ l := by positivity
    have h₄ : h + D₁ * 2 ^ l ≤ D * 2 ^ l := by rw [hD, add_mul]; linarith
    simp only [hg]
    rw [ite_eq_left (by linarith)]
    exact measure_mono (touches_le X T r m a h₄)
  let N : ℕ → ℝ≥0∞ := fun L => ENNReal.ofReal (K * (2 ^ L) ^ n)
  let p : ℕ → ℝ≥0∞ := fun L => ENNReal.ofReal (A₁ * (K * Real.exp (-c₀ * y L)))
  let e : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (-c₁ * y l))
  let Z : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (-c * y l))
  have step : ∀ L, X.law (⋃ j ∈ I L, {ω | ω ∈ touches X T r m a h ∧
      ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) (touchCut X T r m a ω + x j)}) ≤
      N L * (p L * g L + ENNReal.ofReal A₁ * ∑' l, if L < l then e l * g l else 0) := by
    intro L
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (p L * g L + ENNReal.ofReal A₁ *
      ∑' l, if L < l then e l * g l else 0) fun j hj => ?_).trans ?_
    · refine (one S X T r hr hrT m hm a h hh (x j) (v j) (near L j hj).2 L _ (by positivity)
        (F L j) (meas L j) (small L j hj)).trans ?_
      refine add_le_add (mul_le_mul_right (weight L L le_rfl (near L j hj).1) _)
        (mul_le_mul_right (tsum_le_tsum fun l => ?_) _)
      split_ifs with hl
      · rw [← neg_mul]
        exact mul_le_mul_right (weight L l hl.le (near L j hj).1) _
      · exact le_rfl
    · rw [nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (number L)
  have first : ∀ L, N L * p L ≤ ENNReal.ofReal B * Z L := by
    intro L
    simp only [N, p, Z]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ((2:ℝ) ^ L) ^ n ≤ ((2:ℝ) ^ L) ^ (n+1) :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_succ n)
    calc _ = A₁ * K * K * (((2:ℝ) ^ L) ^ n * Real.exp (-c₀ * y L)) := by ring
      _ ≤ A₁ * K * K * (((2:ℝ) ^ L) ^ (n+1) * Real.exp (-c₀ * y L)) := by gcongr
      _ ≤ A₁ * K * K * (M * Real.exp (-c * y L)) :=
        mul_le_mul_of_nonneg_left (half c₀ hb₀ L) (by positivity)
      _ ≤ _ := by
        rw [hB]
        have : 0 ≤ A₁ * K * M * Real.exp (-c * y L) := by positivity
        nlinarith
  have later : ∀ l, (∑ L ∈ Finset.range l, N L) * (ENNReal.ofReal A₁ * e l) ≤
      ENNReal.ofReal B * Z l := by
    intro l
    simp only [N, e, Z]
    rw [← ENNReal.ofReal_sum_of_nonneg fun L _ => by positivity,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Finset.sum_nonneg fun L _ => by
        positivity), ← ENNReal.ofReal_mul hB0, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ K * ((2:ℝ) ^ l) ^ (n+1) * (A₁ * Real.exp (-c₁ * y l)) := by
          gcongr; exact sum_radii n l
      _ = A₁ * K * (((2:ℝ) ^ l) ^ (n+1) * Real.exp (-c₁ * y l)) := by ring
      _ ≤ A₁ * K * (M * Real.exp (-c * y l)) :=
        mul_le_mul_of_nonneg_left (half c₁ hb₁ l) (by positivity)
      _ ≤ _ := by
        rw [hB]
        have : 0 ≤ A₁ * K * M * Real.exp (-c * y l) * K := by positivity
        nlinarith
  calc _ ≤ X.law (⋃ L, ⋃ j ∈ I L, {ω | ω ∈ touches X T r m a h ∧
          ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) (touchCut X T r m a ω + x j)}) := by
        refine measure_mono ?_
        rintro ω ⟨hω,L,j,hj,bad⟩
        simp only [mem_iUnion]
        exact ⟨L,j,hj,hω,bad⟩
    _ ≤ _ := (measure_iUnion_le _).trans (tsum_le_tsum step)
    _ ≤ 2 * ENNReal.ofReal B * ∑' l, Z l * g l := sum_paid N p e g Z _ _ first later
    _ ≤ ENNReal.ofReal (2 * B + 1) * ∑' l, Z l * g l := by
        refine mul_le_mul_left ?_ _
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        congr 1
        refine tsum_congr fun l => ?_
        simp only [hg, Z, hy]
        split_ifs <;> simp

end TetrominoDeposition.Mix
