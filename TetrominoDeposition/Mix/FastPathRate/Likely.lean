/-
Le Chen. L:mix-rate: the chance that a sample is not tame, by a union over the
windows, the segments and the sites in range.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Thin
public import TetrominoDeposition.Mix.LocalMotion.Depth
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell Cell.Extra
open Ages (Diagram)
open Bridge (clock)

universe v

lemma cover_le {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset β) (E : β → Set Ω) {r : ℝ} (h : ∀ b ∈ s, μ.real (E b) ≤ r) :
    μ.real (⋃ b ∈ s, E b) ≤ s.card * r := by
  refine (measureReal_biUnion_finset_le s E).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The integer sites within Y of the origin. -/
noncomputable def near (Y : ℝ) : Finset ℤ := Finset.Icc (-(⌊Y⌋₊ : ℤ)) ⌊Y⌋₊

lemma mem_near {Y : ℝ} {y : ℤ} (h : |(y : ℝ)| ≤ Y) : y ∈ near Y := by
  have h1 : y.natAbs ≤ ⌊Y⌋₊ := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
  rw [near, Finset.mem_Icc]
  omega

lemma card_near {Y : ℝ} (hY : 0 ≤ Y) : ((near Y).card : ℝ) ≤ 2 * Y + 1 := by
  have h : (near Y).card = 2 * ⌊Y⌋₊ + 1 := by rw [near, Int.card_Icc]; omega
  rw [h]
  push_cast
  linarith [Nat.floor_le hY]

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The bound of `UniformMotionPlain` for the displacement, at one tolerance. -/
def MoveBound (D C c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (t r : Time) (y : ℤ), 1 ≤ (r : ℝ) → r ≤ t →
    X.law.real {ω | ∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y,
      p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 y ω ∧
        (δ * (r : ℝ) < |(p.2.1 : ℝ) - (y : ℝ)| ∨
          δ * (r : ℝ) < |p.2.2 - (r : ℝ) * X.speed 0|)} ≤
      C * Real.exp (-(c * δ ^ D * (r : ℝ) / 2))

/-- **The chance of a sample that is not tame.** -/
theorem tame_fail {D C c : ℝ} (hC : 0 < C) (hc : 0 < c) (H : MoveBound X D C c)
    {K m M : ℕ} {ρ : Time} {δ : ℝ} (hK : 0 < K) (hm : 0 < m) (hM : 0 < M) (hρ : 1 ≤ (ρ : ℝ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L : ℝ := (m * M : ℕ) * ρ
    X.law.real {ω | ¬ Tame X K m M (73 * (m * K)) ρ (24 * L) δ ω} ≤
      (585 * (m * K : ℕ)) * Real.exp (-((m * K : ℕ) : ℝ)) + 3 * Real.exp (-(12 * L)) +
      (m * M : ℕ) * (48 * L + 1) * (3 * Real.exp (-(12 * (ρ : ℝ)))) +
      (m * M : ℕ) * (48 * L + 1) * (C * Real.exp (-(c * δ ^ D * ρ / 2))) := by
  intro L
  have hρ0 : (0 : ℝ) < ρ := zero_lt_one.trans_le hρ
  have hmM : 1 ≤ m * M := Nat.mul_pos hm hM
  have hmMr : (1 : ℝ) ≤ (m * M : ℕ) := by exact_mod_cast hmM
  have hmK : (1 : ℝ) ≤ (m * K : ℕ) := by exact_mod_cast Nat.mul_pos hm hK
  have hL : 1 ≤ L := by
    simp only [L]
    nlinarith
  let A := 73 * (m * K)
  let s1 : Finset ℤ := Finset.Icc (-(4 * (A : ℤ))) (4 * (A : ℤ))
  let E1 : ℤ → Set S := fun x => {ω | chain (X.N ω) 0 A x (Ioc 0 (horizon K m))}
  let E2 : Set S := {ω | ∃ x q, X.HasScore 0 L 0 x (0 : ℤ) ω q ∧
    24 * L < |(x : ℝ) - ((0 : ℤ) : ℝ)|}
  let s3 := Finset.range (m * M) ×ˢ near (24 * L)
  let E3 : ℕ × ℤ → Set S := fun z => {ω | ∃ x q,
    X.HasScore ((z.1 : Time) * ρ : Time) ρ 0 x z.2 ω q ∧ 24 * (ρ : ℝ) < |(x : ℝ) - z.2|}
  let s4 := (Finset.range m ×ˢ Finset.Icc 1 M) ×ˢ near (24 * L)
  let E4 : (ℕ × ℕ) × ℤ → Set S := fun z =>
    let t : Time := (((z.1.1 + 1) * M : ℕ) : Time) * ρ
    let r : Time := (z.1.2 : Time) * ρ
    {ω | ∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t z.2,
      p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 z.2 ω ∧
        (δ * (r : ℝ) < |(p.2.1 : ℝ) - (z.2 : ℝ)| ∨
          δ * (r : ℝ) < |p.2.2 - (r : ℝ) * X.speed 0|)}
  have sub : {ω | ¬ Tame X K m M A ρ (24 * L) δ ω} ⊆
      (((⋃ x ∈ s1, E1 x) ∪ E2) ∪ ⋃ z ∈ s3, E3 z) ∪ ⋃ z ∈ s4, E4 z := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
    refine hω ⟨fun x hx hch => n1 x (Finset.mem_Icc.mpr (abs_le.mp hx)) hch, ?_, ?_, ?_⟩
    · intro x q hq
      by_contra hlt
      refine n2 ⟨x, q, ?_, ?_⟩
      · have e : (((m * M : ℕ) : Time) * ρ : Time) = L := by simp [L]
        rw [← e]
        exact hq
      · simpa using not_le.mp hlt
    · intro i hi y hy x q hq
      by_contra hlt
      exact n3 (i, y) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, mem_near hy⟩)
        ⟨x, q, hq, not_le.mp hlt⟩
    · intro j hj i hi hiM y hy p hp he
      by_contra hlt
      exact n4 ((j, i), y) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, Finset.mem_Icc.mpr ⟨hi, hiM⟩⟩, mem_near hy⟩)
        ⟨p, hp, he, Or.inl (not_le.mp hlt)⟩
  have c3 : (s3.card : ℝ) ≤ (m * M : ℕ) * (48 * L + 1) := by
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ((card_near (by positivity)).trans_eq (by ring)) ?_
    positivity
  have c4 : (s4.card : ℝ) ≤ (m * M : ℕ) * (48 * L + 1) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Icc,
      Nat.add_sub_cancel, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ((card_near (by positivity)).trans_eq (by ring)) ?_
    positivity
  have b1 : X.law.real (⋃ x ∈ s1, E1 x) ≤
      (585 * (m * K : ℕ)) * Real.exp (-((m * K : ℕ) : ℝ)) := by
    refine (cover_le s1 E1 (r := Real.exp (-((m * K : ℕ) : ℝ))) fun x _ => ?_).trans ?_
    · refine SpatialTest.depth_tail X.clocks zero_le x (T := ((m * K : ℕ) : ℝ)) ?_
        (by linarith) ?_
      · simp [horizon]
      · simp only [A]
        push_cast
        exact le_rfl
    · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h : s1.card = 8 * A + 1 := by
        simp only [s1, Int.card_Icc]
        omega
      rw [h]
      simp only [A]
      push_cast at hmK ⊢
      linarith
  have b2 : X.law.real E2 ≤ 3 * Real.exp (-(12 * L)) := LocalMotion.depth_tail X le_rfl hL 0
  have b3 : X.law.real (⋃ z ∈ s3, E3 z) ≤
      (m * M : ℕ) * (48 * L + 1) * (3 * Real.exp (-(12 * (ρ : ℝ)))) :=
    (cover_le s3 E3 fun z _ => LocalMotion.depth_tail X (NNReal.coe_nonneg _) hρ z.2).trans
      (mul_le_mul_of_nonneg_right c3 (by positivity))
  have b4 : X.law.real (⋃ z ∈ s4, E4 z) ≤
      (m * M : ℕ) * (48 * L + 1) * (C * Real.exp (-(c * δ ^ D * ρ / 2))) := by
    refine (cover_le s4 E4 fun z hz => ?_).trans (mul_le_mul_of_nonneg_right c4 (by positivity))
    obtain ⟨⟨-, hi⟩, -⟩ : (z.1.1 ∈ Finset.range m ∧ z.1.2 ∈ Finset.Icc 1 M) ∧ _ := by
      simpa only [s4, Finset.mem_product] using hz
    obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi
    have hi1r : (1 : ℝ) ≤ z.1.2 := by exact_mod_cast hi1
    have hr : (ρ : ℝ) ≤ ((z.1.2 : Time) * ρ : Time) := by
      rw [NNReal.coe_mul, NNReal.coe_natCast]
      nlinarith
    refine (H δ hδ hδ1 _ _ z.2 (hρ.trans hr) ?_).trans ?_
    · refine mul_le_mul_left (Nat.cast_le.mpr ?_) ρ
      nlinarith
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC.le
      have := mul_le_mul_of_nonneg_left hr (mul_nonneg hc.le (Real.rpow_nonneg hδ.le D))
      linarith
  have u1 := measureReal_union_le (μ := X.law) (⋃ x ∈ s1, E1 x) E2
  have u2 := measureReal_union_le (μ := X.law) ((⋃ x ∈ s1, E1 x) ∪ E2) (⋃ z ∈ s3, E3 z)
  have u3 := measureReal_union_le (μ := X.law)
    (((⋃ x ∈ s1, E1 x) ∪ E2) ∪ ⋃ z ∈ s3, E3 z) (⋃ z ∈ s4, E4 z)
  have u0 := measureReal_mono sub (measure_ne_top X.law _)
  exact u0.trans (u3.trans (add_le_add (u2.trans (add_le_add (u1.trans (add_le_add b1 b2)) b3)) b4))

end TetrominoDeposition.Mix.FastPathRate
