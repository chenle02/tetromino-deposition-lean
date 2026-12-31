/-
Le Chen. The integer age u with m ≤ A_u² ≤ 2m, from a first m common to
all fractions (Chapter 19).
-/
module

public import TetrominoDeposition.Mix.ShortfallTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Subtract

open Ages (Diagram)

/-- For every n₀ there is a common first m from which each m has an integer age u ≥ max n₀ m with
m ≤ A_u² ≤ 2m. -/
theorem exists_age.{v} (hs : UniformScale.{v}) (hr : UniformScaleRatio.{v}) (n₀ : ℕ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ), m₀ ≤ m →
      ∃ (u : ℕ) (A : ℝ), n₀ ≤ u ∧ m ≤ u ∧ IsScale X u A ∧ (m:ℝ) ≤ A ^ 2 ∧ A ^ 2 ≤ 2 * m := by
  classical
  obtain ⟨c, q, s₀, hc, hq, h1, H⟩ := hs
  obtain ⟨_, r₀, _, h2, R⟩ := hr
  let k : ℕ := max n₀ (max ⌈s₀⌉₊ ⌈r₀⌉₊)
  have ks : s₀ ≤ k := (Nat.le_ceil s₀).trans (by exact_mod_cast (by omega : ⌈s₀⌉₊ ≤ k))
  have kr : r₀ ≤ k := (Nat.le_ceil r₀).trans (by exact_mod_cast (by omega : ⌈r₀⌉₊ ≤ k))
  refine ⟨k + 1, by omega, fun S _ X m hm => ?_⟩
  have sc (n : ℕ) (hn : k ≤ n) : s₀ ≤ (n:ℝ) := ks.trans (by exact_mod_cast hn)
  have sq (n : ℕ) (hn : k ≤ n) {A : ℝ} (hA : IsScale X n A) : A ^ 2 ≤ n := by
    have := ((H S X n (sc n hn)).2 A hA).2
    have p : 0 ≤ A := zero_le_one.trans hA.1
    calc A ^ 2 ≤ Real.sqrt n ^ 2 := pow_le_pow_left₀ p this 2
      _ = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have ex : ∃ n : ℕ, k ≤ n ∧ ∀ A, IsScale X n A → (m:ℝ) ≤ A ^ 2 := by
    have T : Filter.Tendsto (fun n : ℕ => c * (n:ℝ) ^ q) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    obtain ⟨n, hn, hk⟩ := ((T.eventually_ge_atTop (m:ℝ)).and (Filter.eventually_ge_atTop k)).exists
    refine ⟨n, hk, fun A hA => ?_⟩
    have := ((H S X n (sc n hk)).2 A hA).1
    nlinarith [hA.1]
  obtain ⟨a, b⟩ := Nat.find_spec ex
  set u := Nat.find ex
  obtain ⟨A, hA, -⟩ := (H S X u (sc u a)).1
  have mA := b A hA
  have uk : k < u := by
    refine lt_of_le_of_ne a fun e => ?_
    have := sq u a hA
    have : (m:ℝ) ≤ u := mA.trans this
    have : m ≤ u := by exact_mod_cast this
    omega
  have pre := Nat.find_min ex (m := u - 1) (by omega)
  push Not at pre
  obtain ⟨B, hB, Bm⟩ := pre (by omega)
  have cast : ((u - 1 : ℕ) : ℝ) = (u:ℝ) - 1 := by push_cast [show 1 ≤ u by omega]; ring
  have u2 : (2:ℝ) ≤ u := by
    have : 1 ≤ k := by
      have : (1:ℝ) ≤ k := h1.trans ks
      exact_mod_cast this
    exact_mod_cast (by omega : 2 ≤ u)
  have ra := (R S X _ _ B A (kr.trans (by exact_mod_cast (by omega : k ≤ u - 1)))
    (by exact_mod_cast (by omega : u - 1 ≤ u)) hB hA).2
  have Bp : 0 < B := zero_lt_one.trans_le hB.1
  have Ap : 0 < A := zero_lt_one.trans_le hA.1
  have two : (u:ℝ) / ((u - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [cast, div_le_iff₀ (by linarith)]; linarith
  have r2 : A ^ 2 / B ^ 2 ≤ 2 := by
    rw [← div_pow]
    calc (A / B) ^ 2 ≤ Real.sqrt ((u:ℝ) / ((u - 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ra 2
      _ ≤ 2 := by rw [Real.sq_sqrt (by positivity)]; exact two
  rw [div_le_iff₀ (by positivity)] at r2
  refine ⟨u, A, by omega, ?_, hA, mA, by linarith⟩
  exact_mod_cast mA.trans (sq u a hA)

end TetrominoDeposition.Mix.Subtract
