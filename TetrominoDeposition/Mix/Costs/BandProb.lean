/-
Le Chen. Proof of L:mix-cost: the probability of the band estimate. The
number of bins and joins is polynomial in M and their failures are stretched exponentials in
M. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Band
import TetrominoDeposition.Mix.Ordinary.Shape
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)
open Bins (Slopes growth)
open Ordinary (scale_grows)

universe v

/-- A stretched exponential absorbs a power. -/
lemma power_absorb (m : ℕ) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 1 ≤ M →
      M ^ m * Real.exp (-(c * M ^ ν)) ≤ K * Real.exp (-(c / 2 * M ^ ν)) := by
  let n := ⌈m / ν⌉₊
  refine ⟨n.factorial / (c / 2) ^ n, by positivity, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 : M ^ m ≤ (M ^ ν) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    refine Real.rpow_le_rpow_of_exponent_le hM ?_
    have := (div_le_iff₀ hν).1 (Nat.le_ceil (m / ν))
    linarith
  have h2 := Real.pow_div_factorial_le_exp (c / 2 * M ^ ν) (by positivity) n
  have h3 : (M ^ ν) ^ n ≤ n.factorial / (c / 2) ^ n * Real.exp (c / 2 * M ^ ν) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have e : Real.exp (-(c * M ^ ν)) =
      Real.exp (-(c / 2 * M ^ ν)) * Real.exp (-(c / 2 * M ^ ν)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc M ^ m * Real.exp (-(c / 2 * M ^ ν))
      ≤ n.factorial / (c / 2) ^ n * Real.exp (c / 2 * M ^ ν) * Real.exp (-(c / 2 * M ^ ν)) :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The union over the bins and joins of the grid. -/
lemma band_union {S : Type*} [MeasurableSpace S] {X : Diagram S} {s ρ A Q P₀ D M z m B K ξ₁ : ℝ}
    {n : ℕ} (h : Slopes X ρ A Q P₀) (hD : 1 ≤ D) (hQ : 2 * D ≤ Q) (hM : 1 ≤ M) (hm : 0 < m)
    (hn : M * ρ = n * m) (hn6 : 6 ≤ n) (hAB : A ≤ B) (hs : 2 * m ≤ s) {α β ξ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (b₁ : ∀ a ∈ cells ((D + 1) * M),
      X.law.real (joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + a * A ^ 2))ᶜ ≤ α)
    (b₂ : ∀ (i j : ℕ) (k l : ℤ), M * ρ / 2 ≤ ((j:ℝ) - i) * m →
      |(z + l * A ^ 2) - (z + k * A ^ 2)| ≤ (D + 2) * M * A ^ 2 →
        X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - (z + k * A ^ 2)| ≤ A ^ 2 →
          |(y:ℝ) - (z + l * A ^ 2)| ≤ A ^ 2 →
            let e := s - 2 * m + i * m
            let h := ((j:ℝ) - i) * m
            CostsAtLeast X e (e + h) x y (h * phi X.speed (((x:ℝ) - y) / h) - ξ₁ * (h / ρ) * A) ω ∧
              Connects X e (e + h) x y
                (h * phi X.speed (((x:ℝ) - y) / h) + ξ₁ * (h / ρ) * A) ω} ≤ β)
    (hξ₁ : 0 ≤ ξ₁)
    (hξ : 14 * D * P₀ * (3 / n) * M * A + 3 * ξ₁ * M * A + 2 * K ≤ ξ * M * A) :
    X.law.real {ω | ¬ Band X s ρ M A D ξ z ω} ≤
      (2 * D + 7) * M * α + (4 * n + 4) ^ 2 * ((2 * D + 7) * M) ^ 2 * β := by
  have := X.prob
  let L := cells ((D + 1) * M)
  let I := Finset.range (4 * n + 4)
  let Bad₁ : ℤ → Set S := fun a => (joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + a * A ^ 2))ᶜ
  let Bad₂ : (ℕ × ℕ) × ℤ × ℤ → Set S := fun p => {ω |
    M * ρ / 2 ≤ ((p.1.2:ℝ) - p.1.1) * m ∧
      |(z + p.2.2 * A ^ 2) - (z + p.2.1 * A ^ 2)| ≤ (D + 2) * M * A ^ 2 ∧
      ¬ ∀ x y : ℤ, |(x:ℝ) - (z + p.2.1 * A ^ 2)| ≤ A ^ 2 → |(y:ℝ) - (z + p.2.2 * A ^ 2)| ≤ A ^ 2 →
        let e := s - 2 * m + p.1.1 * m
        let h := ((p.1.2:ℝ) - p.1.1) * m
        CostsAtLeast X e (e + h) x y (h * phi X.speed (((x:ℝ) - y) / h) - ξ₁ * (h / ρ) * A) ω ∧
          Connects X e (e + h) x y (h * phi X.speed (((x:ℝ) - y) / h) + ξ₁ * (h / ρ) * A) ω}
  let Z := (I ×ˢ I) ×ˢ L ×ˢ L
  have c₂ : ∀ p ∈ Z, X.law.real (Bad₂ p) ≤ β := by
    rintro ⟨⟨i, j⟩, a, b⟩ -
    by_cases hp : M * ρ / 2 ≤ ((j:ℝ) - i) * m ∧
        |(z + b * A ^ 2) - (z + a * A ^ 2)| ≤ (D + 2) * M * A ^ 2
    · refine (measureReal_mono ?_).trans (b₂ i j a b hp.1 hp.2)
      rintro ω ⟨-, -, hω⟩
      exact hω
    · have e : Bad₂ ((i, j), a, b) = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => hp ⟨hω.1, hω.2.1⟩
      rw [e, measureReal_empty]
      exact hβ
  have cL : (L.card : ℝ) ≤ (2 * D + 7) * M := by
    refine (cells_card (by positivity)).trans ?_
    nlinarith
  have cZ : (Z.card : ℝ) ≤ (4 * n + 4) ^ 2 * ((2 * D + 7) * M) ^ 2 := by
    simp only [Z, Finset.card_product, I, Finset.card_range]
    push_cast
    rw [sq (4 * (n:ℝ) + 4), sq ((2 * D + 7) * M)]
    gcongr
  have incl : {ω | ¬ Band X s ρ M A D ξ z ω} ⊆ (⋃ a ∈ L, Bad₁ a) ∪ ⋃ p ∈ Z, Bad₂ p := by
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    refine hω (band_of h hD hQ hM hm hn hn6 hAB hs (K := K) (ξ₁ := ξ₁) ?_ ?_ hξ₁ hξ)
    · intro a ha
      by_contra h
      exact hno.1 (mem_biUnion ha h)
    · intro i hi j hj a ha b hb h1 h2
      by_contra h
      exact hno.2 (mem_biUnion (x := ((i, j), a, b)) (Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨hi, hj⟩, Finset.mem_product.2 ⟨ha, hb⟩⟩)) ⟨h1, h2, h⟩)
  calc X.law.real {ω | ¬ Band X s ρ M A D ξ z ω}
      ≤ X.law.real ((⋃ a ∈ L, Bad₁ a) ∪ ⋃ p ∈ Z, Bad₂ p) := measureReal_mono incl
    _ ≤ X.law.real (⋃ a ∈ L, Bad₁ a) + X.law.real (⋃ p ∈ Z, Bad₂ p) := measureReal_union_le _ _
    _ ≤ ∑ a ∈ L, X.law.real (Bad₁ a) + ∑ p ∈ Z, X.law.real (Bad₂ p) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ L.card * α + Z.card * β := by
        refine add_le_add ?_ ?_
        · exact (Finset.sum_le_sum b₁).trans (by rw [Finset.sum_const, nsmul_eq_mul])
        · exact (Finset.sum_le_sum c₂).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ _ := by gcongr

theorem band_prob (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HJ : UniformJoins.{v})
    (HB : UniformBins.{v}) {D ξ : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ρ A M s z : ℝ), r₀ ≤ ρ → M₀ ≤ M →
        IsScale X ρ A → M * ρ ≤ s →
          X.law.real {ω | ¬ Band X s ρ M A D ξ z ω} ≤ C * Real.exp (-(c * M ^ ν)) := by
  obtain ⟨P₀, r₁, hP₀, hr₁, hG⟩ := growth HS HP (Q := 2 * D) (by linarith)
  obtain ⟨k, hk, hJk⟩ := HJ
  obtain ⟨_, _, s₀, -, -, hs₀, hS⟩ := HS
  obtain ⟨_, _, _, t₀, -, -, -, -, ht₀, hR⟩ := HP
  let n : ℕ := ⌈168 * D * P₀ / ξ⌉₊ + 6
  have hn6 : 6 ≤ n := Nat.le_add_left _ _
  have hn6' : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0:ℝ) < n := by linarith
  have hnξ : 14 * D * P₀ * (3 / n) ≤ ξ / 4 := by
    have h1 : 168 * D * P₀ / ξ ≤ n := (Nat.le_ceil _).trans (by simp [n])
    rw [div_le_iff₀ hξ] at h1
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    linarith
  obtain ⟨J, hJ1, hJ⟩ := hJk (4 * n + 8) (by linarith)
  obtain ⟨F, c₁, ν₁, M₁, r₂, hF, hc₁, hν₁, -, hM₁, hr₂, hBins⟩ :=
    HB (2 * (D + 2)) (ξ / 12) (by linarith) (by positivity)
  let T : ℝ := max (8 * J / ξ) (J * n)
  have hT1 : 1 ≤ T := (by nlinarith : (1:ℝ) ≤ J * n).trans (le_max_right _ _)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let ν' : ℝ := 1 / (4 * k)
  have hν' : 0 < ν' := by positivity
  let ν := min ν' ν₁
  have hν : 0 < ν := lt_min hν' hν₁
  let c₃ := min 1 (c₁ * (1 / 2) ^ ν₁)
  have hc₃ : 0 < c₃ := lt_min one_pos (by positivity)
  obtain ⟨K₀, hK₀, habs⟩ := power_absorb 2 hc₃ hν
  let g := 2 * D + 7
  let N : ℝ := 4 * n + 4
  have hg : 1 ≤ g := by simp only [g]; linarith
  refine ⟨(g * J + N ^ 2 * g ^ 2 * F) * K₀, c₃ / 2, ν, max (max (2 * M₁) n) (T ^ 4),
    max (max r₁ r₂) (max s₀ t₀), by positivity, by positivity, hν,
    (one_le_pow₀ hT1).trans (le_max_right _ _), hr₁.trans ((le_max_left _ _).trans
      (le_max_left _ _)), ?_⟩
  intro S _ X ρ A M s z hρ hM hA hs
  have := X.prob
  have ρ₁ : r₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have ρ₂ : r₂ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have ρ₃ : s₀ ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have ρ₄ : t₀ ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have M1 : 2 * M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have M2 : (n:ℝ) ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have M3 : T ^ 4 ≤ M := (le_max_right _ _).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have sl := hG S X ρ A ρ₁ hA
  have hρ0 := sl.r_pos
  have hA0 := sl.A_pos
  let q := M ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hqT : T ≤ q := by
    by_contra hn
    exact (pow_lt_pow_left₀ (not_le.1 hn) hq0.le four_ne_zero).not_ge (hq4 ▸ M3)
  have hq1 : 1 ≤ q := hT1.trans hqT
  let m := M * ρ / n
  have hm : 0 < m := by positivity
  have hmn : M * ρ = n * m := by simp only [m]; field_simp
  have hρm : ρ ≤ m := by
    simp only [m]; rw [le_div_iff₀ hn0]
    calc ρ * n ≤ ρ * M := by gcongr
      _ = _ := mul_comm _ _
  obtain ⟨B, hBs, -⟩ := (hS S X m (ρ₃.trans hρm)).1
  have hAB : A ≤ B := scale_grows hρ0.le hρm hA hBs
  have hBq : B ≤ q ^ 2 * A := by
    have h1 := (hR S X ρ m A B ρ₄ hρm hA hBs).2.2
    rw [div_le_iff₀ hA0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hA0.le)
    rw [← pow_mul, hq4]
    simp only [m]
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 0 < M * ρ := by positivity
    nlinarith
  let u := M ^ ν'
  have hu1 : 1 ≤ u := Real.one_le_rpow hM1 hν'.le
  have huk : u ^ k = q := by
    simp only [u, q, ν']
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    congr 1
    field_simp
  let K := J * B * u ^ k
  have hK : 2 * K ≤ ξ / 4 * M * A := by
    have h1 : 8 * J ≤ ξ * q := by
      have := (div_le_iff₀ hξ).1 ((le_max_left _ _).trans hqT)
      linarith
    have h2 : K ≤ J * (q ^ 2 * A) * q := by simp only [K]; rw [huk]; gcongr
    have h3 : 8 * J * (q ^ 3 * A) ≤ ξ * q * (q ^ 3 * A) := by gcongr
    calc 2 * K ≤ 8 * J * (q ^ 3 * A) / 4 := by linarith
      _ ≤ ξ * q * (q ^ 3 * A) / 4 := by linarith
      _ = ξ / 4 * q ^ 4 * A := by ring
      _ = _ := by rw [hq4]
  have hJm : J * u ^ k ≤ m := by
    rw [huk]
    simp only [m]
    rw [le_div_iff₀ hn0]
    have h1 : J * n ≤ q := (le_max_right _ _).trans hqT
    have h2 : q * q ≤ M := by
      rw [← hq4]
      calc q * q = q ^ 2 * 1 := by ring
        _ ≤ q ^ 2 * q ^ 2 := by gcongr; exact one_le_pow₀ hq1
        _ = _ := by ring
    have h3 : 1 ≤ ρ := hr₁.trans ρ₁
    calc J * q * n = J * n * q := by ring
      _ ≤ q * q := by gcongr
      _ ≤ M * 1 := by linarith
      _ ≤ M * ρ := by gcongr
  have hs2 : 2 * m ≤ s := by
    have : 6 * m ≤ M * ρ := by rw [hmn]; gcongr
    linarith
  let G := Real.exp (-(c₃ * M ^ ν))
  have hG1 : Real.exp (-u) ≤ G := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc c₃ * M ^ ν ≤ 1 * M ^ ν' := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_left _ _
      _ = u := one_mul _
  have hG2 {M' : ℝ} (h : M / 2 ≤ M') : Real.exp (-(c₁ * M' ^ ν₁)) ≤ G := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc c₃ * M ^ ν ≤ c₁ * (1 / 2) ^ ν₁ * M ^ ν₁ := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_right _ _
      _ = c₁ * (M / 2) ^ ν₁ := by
          rw [mul_assoc, ← Real.mul_rpow (by norm_num) hM0.le]
          congr 2; ring
      _ ≤ _ := by gcongr
  have hG0 : 0 < G := Real.exp_pos _
  have main := band_union (z := z) (K := K) (ξ₁ := ξ / 12) (ξ := ξ) sl hD le_rfl hM1 hm hmn hn6 hAB
    hs2 (α := J * G) (β := F * G) (by positivity) (by positivity)
    (fun a _ => (hJ S X m B u (s - 2 * m) (z + a * A ^ 2) hu1 hJm hBs (by linarith)).trans
      (by gcongr)) (fun i j a b h1 h2 => ?_) (by positivity) ?_
  · refine main.trans ?_
    calc (2 * D + 7) * M * (J * G) + (4 * n + 4) ^ 2 * ((2 * D + 7) * M) ^ 2 * (F * G)
        = g * M * (J * G) + N ^ 2 * (g * M) ^ 2 * (F * G) := rfl
      _ ≤ g * M ^ 2 * (J * G) + N ^ 2 * (g * M) ^ 2 * (F * G) := by
          gcongr
          nlinarith
      _ = (g * J + N ^ 2 * g ^ 2 * F) * (M ^ 2 * G) := by ring
      _ ≤ (g * J + N ^ 2 * g ^ 2 * F) * (K₀ * Real.exp (-(c₃ / 2 * M ^ ν))) :=
          mul_le_mul_of_nonneg_left (habs M hM1) (by positivity)
      _ = _ := by ring
  · let M' := ((j:ℝ) - i) * m / ρ
    have hM' : M / 2 ≤ M' := by
      simp only [M']; rw [le_div_iff₀ hρ0]; linarith
    have e : M' * ρ = ((j:ℝ) - i) * m := div_mul_cancel₀ _ hρ0.ne'
    have hi0 : (0:ℝ) ≤ i * m := by positivity
    have h3 := (hBins S X ρ A M' (s - 2 * m + i * m) (z + b * A ^ 2) (z + a * A ^ 2) ρ₂
      (by linarith) hA (by linarith) (h2.trans (by
        have : (D + 2) * M ≤ 2 * (D + 2) * M' := by nlinarith
        gcongr))).2
    rw [e] at h3
    exact h3.trans (by gcongr; exact hG2 hM')
  · have h1 : 14 * D * P₀ * (3 / n) * M * A ≤ ξ / 4 * M * A := by gcongr
    have h2 : 0 < ξ * M * A := by positivity
    linarith

end TetrominoDeposition.Mix.Costs
