/-
Le Chen. Proof of L:mix-cost: the upper bound for paths with few
subdivisions. Two sites at most w^m B² apart are joined in n equal steps, where n is a power
of w. The scale of one step is so large that a step moves by at most two of its widths. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Parts
public import TetrominoDeposition.Mix.Costs.BandProb
import TetrominoDeposition.Mix.Ordinary.Shape
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)

universe v

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

/-- Equal steps in a row. -/
lemma connects_chain {r t K : ℝ} (ht : 0 ≤ t) {Y : ℕ → ℤ} (n : ℕ)
    (h : ∀ i < n + 1, Connects X (r + i * t) (r + (i + 1) * t) (Y (i + 1)) (Y i) K ω) :
    Connects X r (r + (n + 1) * t) (Y (n + 1)) (Y 0) ((n + 1) * K) ω := by
  induction n with
  | zero => simpa using h 0 (by omega)
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h (n + 1) (by omega)
    push_cast at h2 ⊢
    have h3 := connects_two (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht])
      (by nlinarith) h2 h1
    convert h3 using 1
    ring

/-- The cell of a site. -/
lemma cell_near {x z R W : ℝ} (hW : 0 < W) (hx : |x - z| ≤ R * W) :
    ∃ k ∈ cells R, |x - (z + k * W)| ≤ W := by
  have h1 := abs_sub_round ((x - z) / W)
  have h2 : |(x - z) / W| ≤ R := by rwa [abs_div, abs_of_pos hW, div_le_iff₀ hW]
  set k := round ((x - z) / W)
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have h3 := Int.lt_floor_add_one R
  refine ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have : (-(⌊R⌋ + 2) : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · have : (k:ℝ) ≤ ⌊R⌋ + 2 := by linarith
    exact_mod_cast this
  · have e : x - (z + k * W) = ((x - z) / W - k) * W := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hW]
    nlinarith

/-- The sites of the steps between y and x. -/
def steps (n : ℕ) (x y : ℤ) (i : ℕ) : ℤ := y + round ((i:ℝ) * ((x:ℝ) - y) / n)

lemma steps_first (n : ℕ) (x y : ℤ) : steps n x y 0 = y := by simp [steps]

lemma steps_last {n : ℕ} (hn : 0 < n) (x y : ℤ) : steps n x y n = x := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have e : (n:ℝ) * ((x:ℝ) - y) / n = ((x - y : ℤ) : ℝ) := by push_cast; field_simp
  rw [steps, e, round_intCast]
  ring

lemma steps_move {n : ℕ} (hn : 0 < n) (x y : ℤ) (i : ℕ) :
    |(steps n x y (i + 1) : ℝ) - steps n x y i| ≤ |(x:ℝ) - y| / n + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := abs_sub_round (((i + 1 : ℕ):ℝ) * ((x:ℝ) - y) / n)
  have h2 := abs_sub_round ((i:ℝ) * ((x:ℝ) - y) / n)
  have e : ((i + 1 : ℕ):ℝ) * ((x:ℝ) - y) / n = (i:ℝ) * ((x:ℝ) - y) / n + ((x:ℝ) - y) / n := by
    push_cast; ring
  have h3 : |((x:ℝ) - y) / n| = |(x:ℝ) - y| / n := by rw [abs_div, abs_of_pos hn']
  unfold steps
  push_cast at h1 h2 e ⊢
  rw [← h3]
  rw [abs_le] at h1 h2 ⊢
  have h4 := le_abs_self (((x:ℝ) - y) / n)
  have h5 := neg_abs_le (((x:ℝ) - y) / n)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- All steps are near z if one end is. -/
lemma steps_near {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) {x y : ℤ} {z W : ℝ}
    (h : |(x:ℝ) - z| ≤ W ∨ |(y:ℝ) - z| ≤ W) (hd : |(x:ℝ) - y| ≤ W) :
    |(steps n x y i : ℝ) - z| ≤ 2 * W + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := abs_sub_round ((i:ℝ) * ((x:ℝ) - y) / n)
  let l : ℝ := i / n
  have l0 : 0 ≤ l := by positivity
  have l1 : l ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hi)
  have e : (i:ℝ) * ((x:ℝ) - y) / n = l * ((x:ℝ) - y) := by simp only [l]; ring
  have h2 : |l * ((x:ℝ) - y)| ≤ W := by
    rw [abs_mul, abs_of_nonneg l0]
    nlinarith [abs_nonneg ((x:ℝ) - y)]
  have h3 : |(1 - l) * ((x:ℝ) - y)| ≤ W := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg ((x:ℝ) - y)]
  unfold steps
  push_cast
  rw [e] at h1 ⊢
  rw [abs_le] at h1 h2 h3 ⊢
  rcases h with h | h <;> rw [abs_le] at h <;> constructor <;>
    nlinarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The joins of a grid of windows connect all pairs of sites of one window. -/
theorem few_of {s H W z A K : ℝ} {n : ℕ} (hn : 0 < n) (hH : 0 < H) (hA : 1 ≤ A)
    (hW : W ≤ n * A ^ 2)
    (hJ : ∀ j ∈ Finset.range (4 * n + 1), ∀ k ∈ cells (2 * n + 1),
      ω ∈ joinsNear X (s + j * (H / n)) (H / n) A 4 K (z + k * A ^ 2))
    {r f : ℝ} {x y : ℤ} (hw : InWindow s H W z r f x y) (hd : |(x:ℝ) - y| ≤ W) :
    Connects X r f x y (n * K) ω := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  set t := H / n with ht
  have t0 : 0 < t := by positivity
  have hHt : H = n * t := by rw [ht]; field_simp
  set g := (f - r) / n with hg
  have g1 : t ≤ g := div_le_div_of_nonneg_right h3 hn'.le
  have g2 : g ≤ 2 * t := by
    rw [hg, div_le_iff₀ hn']; linarith
  have hfr : f - r = n * g := by rw [hg]; field_simp
  have step (i : ℕ) (hi : i < n) :
      Connects X (r + i * g) (r + (i + 1) * g) (steps n x y (i + 1)) (steps n x y i) K ω := by
    have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    obtain ⟨k, hk, hk'⟩ := cell_near (R := 2 * n + 1) (z := z) (W := A ^ 2) (by linarith)
      ((steps_near hn hi.le h5 hd).trans (by nlinarith))
    have q0 : 0 ≤ (r + i * g - s) / t :=
      div_nonneg (by nlinarith [mul_nonneg i0 (t0.le.trans g1)]) t0.le
    set j := ⌊(r + i * g - s) / t⌋₊ with hj
    have j1 := Nat.floor_le q0
    have j2 := Nat.lt_floor_add_one ((r + i * g - s) / t)
    rw [← hj, le_div_iff₀ t0] at j1
    rw [← hj, div_lt_iff₀ t0] at j2
    have hin : r + (i + 1) * g ≤ f := by nlinarith
    have jm : j ∈ Finset.range (4 * n + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have : (j:ℝ) * t ≤ 4 * n * t := by nlinarith
      have := le_of_mul_le_mul_right this t0
      exact_mod_cast this
    have hm := steps_move hn x y i
    have hm' : |(x:ℝ) - y| / n ≤ A ^ 2 := by
      rw [div_le_iff₀ hn']; linarith
    refine hJ j jm k hk _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_
      (hk'.trans (by linarith))
    calc |(steps n x y (i + 1) : ℝ) - (z + k * A ^ 2)|
        ≤ |(steps n x y (i + 1) : ℝ) - steps n x y i| + |(steps n x y i : ℝ) - (z + k * A ^ 2)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc := connects_chain (t0.le.trans g1) n step
  rw [steps_first, ← Nat.succ_eq_add_one, steps_last hn] at hc
  push_cast at hc hfr ⊢
  rwa [← hfr, add_sub_cancel] at hc

end OneSample

/-- **The upper bound with few subdivisions.** -/
theorem fewUpper (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HJ : UniformJoins.{v}) :
    FewUpper.{v} := by
  intro m
  obtain ⟨k, -, hJk⟩ := HJ
  obtain ⟨J, hJ1, hJ⟩ := hJk 4 (by norm_num)
  obtain ⟨_, _, s₀, -, -, hs₀, hS⟩ := HS
  obtain ⟨_, b, R, t₀, ha, hab, hb, hR1, ht₀, hR⟩ := HP
  have hb0 : 0 < 1 - 2 * b := by linarith
  set e := ⌈1 / (1 - 2 * b)⌉₊
  have he : 1 ≤ e * (1 - 2 * b) := (div_le_iff₀ hb0).1 (Nat.le_ceil _)
  set c₁ := 2 * (R ^ 2) ^ e with hc₁
  have c1 : 1 ≤ c₁ := by
    have : 1 ≤ (R ^ 2) ^ e := one_le_pow₀ (one_le_pow₀ hR1)
    linarith
  obtain ⟨K₀, hK₀, habs⟩ := power_absorb (2 * (m * e)) (c := 2) (ν := 1) two_pos one_pos
  set L := max s₀ t₀
  have hL : 1 ≤ L := hs₀.trans (le_max_left _ _)
  have a1 : 1 ≤ c₁ * J * 2 ^ k := by
    have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 hJ1) this
  have a2 : 0 ≤ c₁ * L := by positivity
  have a3 : 0 ≤ 55 * c₁ ^ 2 * J * K₀ := by positivity
  refine ⟨m * e + k, c₁ * J * 2 ^ k + c₁ * L + 55 * c₁ ^ 2 * J * K₀, by linarith, ?_⟩
  intro S _ X s H B z w hw hH hB hs
  have := X.prob
  have w0 : 0 < w := by linarith
  have wp (i : ℕ) : 1 ≤ w ^ i := one_le_pow₀ hw
  set P := w ^ (m * e + k) with hP
  have P1 : 1 ≤ P := wp _
  have hPe : P = w ^ (m * e) * w ^ k := pow_add _ _ _
  have H1 : c₁ * J * 2 ^ k * P ≤ H := le_trans (by gcongr; linarith) hH
  have H2 : c₁ * L * P ≤ H := le_trans (by gcongr; linarith) hH
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) H1
  -- the number of steps
  set Z := R ^ 2 * w ^ m with hZ
  have Z1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (wp m)
  set n := ⌈Z ^ e⌉₊ with hn
  have n1 : Z ^ e ≤ n := Nat.le_ceil _
  have n1' : (1:ℝ) ≤ n := (one_le_pow₀ Z1).trans n1
  have n0 : (0:ℝ) < n := by linarith
  have n0' : 0 < n := by exact_mod_cast n0
  have n2 : (n:ℝ) ≤ c₁ * w ^ (m * e) := by
    have h1 : (n:ℝ) < Z ^ e + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Z ^ e = (R ^ 2) ^ e * w ^ (m * e) := by rw [hZ, mul_pow, pow_mul]
    have h3 : 1 ≤ Z ^ e := one_le_pow₀ Z1
    rw [hc₁, mul_assoc, ← h2]
    linarith
  have hnP : (n:ℝ) ≤ c₁ * P := n2.trans (by
    gcongr
    rw [hPe]
    exact le_mul_of_one_le_right (by positivity) (wp k))
  set t := H / n with ht
  have htL : L ≤ t := by
    rw [ht, le_div_iff₀ n0]
    calc L * n ≤ L * (c₁ * P) := by gcongr
      _ = c₁ * L * P := by ring
      _ ≤ H := H2
  have hts : s₀ ≤ t := (le_max_left _ _).trans htL
  have t0 : 0 < t := by positivity
  have htH : t ≤ H := div_le_self H0.le n1'
  obtain ⟨A, hA, -⟩ := (hS S X t hts).1
  have A1 : 1 ≤ A := hA.1
  have A0 : 0 < A := by linarith
  have hHt : H / t = n := by rw [ht]; field_simp
  have hAB : A ≤ B := Ordinary.scale_grows t0.le htH hA hB
  have B0 : 0 < B := by linarith
  -- one step moves by at most one width
  have hW : w ^ m * B ^ 2 ≤ n * A ^ 2 := by
    have h1 := (hR S X t H A B ((le_max_right _ _).trans htL) htH hA hB).2.1
    rw [hHt, div_le_iff₀ A0] at h1
    have h2 : B ^ 2 ≤ (R * (n:ℝ) ^ b * A) ^ 2 := pow_le_pow_left₀ B0.le h1 2
    have h3 : Z ≤ (n:ℝ) ^ (1 - 2 * b) := by
      calc Z = Z ^ (1:ℝ) := (Real.rpow_one Z).symm
        _ ≤ Z ^ (e * (1 - 2 * b)) := Real.rpow_le_rpow_of_exponent_le Z1 he
        _ = (Z ^ e) ^ (1 - 2 * b) := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) n1 hb0.le
    have h4 : (n:ℝ) ^ (1 - 2 * b) * ((n:ℝ) ^ b) ^ 2 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0]
      convert Real.rpow_one (n:ℝ) using 2
      push_cast; ring
    calc w ^ m * B ^ 2 ≤ w ^ m * (R * (n:ℝ) ^ b * A) ^ 2 := by gcongr
      _ = Z * ((n:ℝ) ^ b) ^ 2 * A ^ 2 := by rw [hZ]; ring
      _ ≤ (n:ℝ) ^ (1 - 2 * b) * ((n:ℝ) ^ b) ^ 2 * A ^ 2 := by gcongr
      _ = _ := by rw [h4]
  set K := J * A * (2 * w) ^ k with hK
  have hJt : J * (2 * w) ^ k ≤ t := by
    rw [ht, le_div_iff₀ n0, mul_pow]
    calc J * (2 ^ k * w ^ k) * n ≤ J * (2 ^ k * w ^ k) * (c₁ * w ^ (m * e)) := by gcongr
      _ = c₁ * J * 2 ^ k * P := by rw [hPe]; ring
      _ ≤ H := H1
  have hcost : n * K ≤ (c₁ * J * 2 ^ k + c₁ * L + 55 * c₁ ^ 2 * J * K₀) * P * B := by
    calc n * K ≤ c₁ * w ^ (m * e) * (J * B * (2 * w) ^ k) := by rw [hK]; gcongr
      _ = c₁ * J * 2 ^ k * P * B := by rw [hPe, mul_pow]; ring
      _ ≤ _ := by gcongr; linarith
  -- the union
  set I := Finset.range (4 * n + 1) ×ˢ cells (2 * n + 1)
  let E : ℕ × ℤ → Set S := fun i => (joinsNear X (s + i.1 * t) t A 4 K (z + i.2 * A ^ 2))ᶜ
  have hE (i : ℕ × ℤ) : X.law.real (E i) ≤ J * Real.exp (-(2 * w)) :=
    hJ S X t A (2 * w) _ _ (by linarith) hJt hA (by
      have : (0:ℝ) ≤ i.1 * t := by positivity
      linarith)
  have hsub : {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (w ^ m * B ^ 2) z r f x y →
      |(x:ℝ) - y| ≤ w ^ m * B ^ 2 → Connects X r f x y
        ((c₁ * J * 2 ^ k + c₁ * L + 55 * c₁ ^ 2 * J * K₀) * P * B) ω} ⊆ ⋃ i ∈ I, E i := by
    intro ω hω
    by_contra hn
    refine hω fun r f x y h1 h2 => ?_
    have h3 := few_of (X := X) (ω := ω) (K := K) n0' H0 A1 hW (fun j hj l hl => by
      by_contra hh
      exact hn (mem_iUnion₂.2 ⟨(j, l), Finset.mem_product.2 ⟨hj, hl⟩, hh⟩)) h1 h2
    exact fun u h5 h6 => by
      obtain ⟨q, V, h7, h8⟩ := h3 u h5 h6
      exact ⟨q, V, h7, h8.trans hcost⟩
  have hcard : (I.card : ℝ) ≤ 55 * (n:ℝ) ^ 2 := by
    have h1 := cells_card (R := 2 * n + 1) (by positivity)
    rw [Finset.card_product, Finset.card_range]
    push_cast
    calc (4 * (n:ℝ) + 1) * (cells (2 * n + 1)).card
        ≤ (5 * n) * (11 * n) := by gcongr <;> linarith
      _ = _ := by ring
  have hw2 := habs w hw
  rw [Real.rpow_one, div_self two_ne_zero, one_mul] at hw2
  calc _ ≤ X.law.real (⋃ i ∈ I, E i) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ I, X.law.real (E i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ I, J * Real.exp (-(2 * w)) := Finset.sum_le_sum fun i _ => hE i
    _ = I.card * (J * Real.exp (-(2 * w))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 55 * (c₁ * w ^ (m * e)) ^ 2 * (J * Real.exp (-(2 * w))) := by
        gcongr
        exact hcard.trans (by gcongr)
    _ = 55 * c₁ ^ 2 * J * (w ^ (2 * (m * e)) * Real.exp (-(2 * w))) := by
        rw [mul_pow, ← pow_mul, mul_comm (m * e) 2]; ring
    _ ≤ 55 * c₁ ^ 2 * J * (K₀ * Real.exp (-w)) := by gcongr
    _ = 55 * c₁ ^ 2 * J * K₀ * Real.exp (-w) := by ring
    _ ≤ _ := by gcongr; linarith

end TetrominoDeposition.Mix.Costs
