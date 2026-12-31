/-
Le Chen. The upper bound of E:power-cost from its three parts: on a clock space, for every
large k, the calm clocks with a typical score are confined with probability 3/4, the
pigeonhole over tubes boosts the score, and the gain k^(−1+τ/2)/4 over the time k⁴ has
probability at least exp(−16 k³). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateParts
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

universe u

namespace TetrominoDeposition.Cell

open Graphical Competition Traced

namespace Rate

/-- The numbers of the assembly, for k with k^(1−τ) ≥ 2808. -/
lemma numbers {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {k : ℕ} (hx : 2808 ≤ (k : ℝ) ^ (1 - τ)) :
    2808 ≤ (k : ℝ) ∧ 1 ≤ shortWin τ k ∧ shortWin τ k ≤ k ∧
    2 * (4 * ((73 * shortWin τ k : ℕ) : ℝ) + tol τ k * k) ≤ (⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℝ) ∧
    ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) ≤ (k : ℝ) ^ (-1 + τ / 2) * ((k ^ 3 * k : ℕ) : ℝ) / 4 ∧
    8 ≤ (k : ℝ) ^ (-1 + τ / 2) * ((k ^ 3 * k : ℕ) : ℝ) ∧
    ((k : ℝ) ^ (-1 + τ / 2)) ^ 2 *
      (((k ^ 3 : ℕ) : ℝ) * ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k)) ≤
      5 * (k : ℝ) ^ 3 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith : 1 - τ ≠ 0)] at hx
    norm_num at hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hk0 : (0 : ℝ) < k := by linarith
  have hxk : (k : ℝ) ^ (1 - τ) ≤ k := by
    have := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith : 1 - τ ≤ 1)
    rwa [Real.rpow_one] at this
  have hx0 : (0 : ℝ) < (k : ℝ) ^ (1 - τ) := by linarith
  have rup : ((shortWin τ k : ℕ) : ℝ) < (k : ℝ) ^ (1 - τ) / 2000 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have wlo : (k : ℝ) ^ (1 - τ) ≤ (⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℝ) := Nat.le_ceil _
  have wup : (⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℝ) < (k : ℝ) ^ (1 - τ) + 1 := Nat.ceil_lt_add_one hx0.le
  have etol : (k : ℝ) ^ (-τ) * k = (k : ℝ) ^ (1 - τ) := by
    rw [show (1 : ℝ) - τ = -τ + 1 by ring, Real.rpow_add hk0, Real.rpow_one]
  have hn : ((k ^ 3 * k : ℕ) : ℝ) = (k : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    ring
  have elam : (k : ℝ) ^ (-1 + τ / 2) * (k : ℝ) ^ (4 : ℝ) = (k : ℝ) ^ (3 + τ / 2) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have big : (k : ℝ) ≤ (k : ℝ) ^ (3 + τ / 2) := by
    have := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith : (1 : ℝ) ≤ 3 + τ / 2)
    rwa [Real.rpow_one] at this
  refine ⟨by linarith, Nat.ceil_pos.mpr (by positivity),
    Nat.ceil_le.mpr (by linarith), ?_, ?_, ?_, ?_⟩
  · unfold tol
    push_cast
    linarith only [rup, wlo, etol, hx]
  · have s4 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).mpr (by linarith)
    have p0 : (0 : ℝ) < (k : ℝ) ^ ((12 : ℝ) / 5) := Real.rpow_pos_of_pos hk0 _
    have key : (k : ℝ) ^ ((12 : ℝ) / 5) * 4 ≤ (k : ℝ) ^ (3 + τ / 2) := by
      calc (k : ℝ) ^ ((12 : ℝ) / 5) * 4 ≤ (k : ℝ) ^ ((12 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left s4 p0.le
        _ = (k : ℝ) ^ ((12 : ℝ) / 5 + 1 / 2) := (Real.rpow_add hk0 _ _).symm
        _ ≤ (k : ℝ) ^ (3 + τ / 2) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    rw [hn, ← Real.rpow_mul hk0.le, elam, show (4 : ℝ) * (3 / 5) = 12 / 5 by norm_num]
    linarith only [key]
  · rw [hn, elam]
    linarith only [big, hxk, hx]
  · have hl : ((k : ℝ) ^ (-1 + τ / 2)) ^ 2 * (k : ℝ) ^ (1 - τ) = (k : ℝ)⁻¹ := by
      rw [sq, ← Real.rpow_add hk0, ← Real.rpow_add hk0, ← Real.rpow_neg_one]
      congr 1
      ring
    have l0 : 0 ≤ ((k : ℝ) ^ (-1 + τ / 2)) ^ 2 := sq_nonneg _
    have wle : 2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1 ≤ 5 * (k : ℝ) ^ (1 - τ) := by
      push_cast
      linarith only [wup, hx]
    calc ((k : ℝ) ^ (-1 + τ / 2)) ^ 2 *
          (((k ^ 3 : ℕ) : ℝ) * ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k))
        ≤ ((k : ℝ) ^ (-1 + τ / 2)) ^ 2 *
          (((k ^ 3 : ℕ) : ℝ) * ((5 * (k : ℝ) ^ (1 - τ)) * k)) := by gcongr
      _ = 5 * (((k : ℝ) ^ (-1 + τ / 2)) ^ 2 * (k : ℝ) ^ (1 - τ)) * (k : ℝ) ^ 4 := by
          push_cast
          ring
      _ = 5 * (k : ℝ) ^ 3 := by
          rw [hl]
          field_simp

open Extra

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- When the clocks are rarely not calm and the height at the origin is rarely
below c₀, the field is confined with probability 3/4. -/
lemma conf_likely (h : MarkedClocks α P N B) {k K D r₀ w₀ : ℕ} {δ : ℝ} (hk : 0 < k)
    (hr₀ : 1 ≤ r₀) (hr₀k : r₀ ≤ k) (hDK : D ≤ K) (hδ : 0 ≤ δ)
    (hw : 2 * (4 * (D : ℝ) + δ * k) ≤ w₀)
    (hcalm : P {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ} ≤
      ENNReal.ofReal (1 / 8))
    {c₀ : ℝ}
    (hlow : P {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} ≤
      ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (3 / 4) ≤ P {ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} := by
  have hbox : Finset.Icc (-(8 * (K : ℤ))) (8 * K) ⊆
      Finset.Ico (-(8 * (K : ℤ))) (-(8 * (K : ℤ)) + ((16 * K + 1 : ℕ) : ℤ)) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_Ico]
    push_cast
    constructor <;> omega
  have cover : ∀ᵐ ω ∂P, ω ∈ ({ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
      {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ} ∪
      {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} : Set Ω) := by
    filter_upwards [search_event h.1] with ω hω
    by_cases hc : Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ
    · by_cases hs : c₀ ≤ flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0
      · exact Or.inl (Or.inl (calm_conf _ _ hω.1 hk (pow_pos hk 3) hr₀ hr₀k hDK hδ hbox hw hc hs))
      · exact Or.inr (not_le.mp hs)
    · exact Or.inl (Or.inr hc)
  have one : (1 : ℝ≥0∞) ≤ P {ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} +
      ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P ({ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
          {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ} ∪
          {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀}) :=
          measure_mono_ae (cover.mono fun ω hω _ => hω)
      _ ≤ P ({ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
          {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ}) +
          P {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} := measure_union_le _ _
      _ ≤ P {ω | clocksOf N B ω ∈ confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} +
          P {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) K D r₀ (velocity P N (marks ∘ B) 0) δ} +
          P {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} := by
          gcongr
          exact measure_union_le _ _
      _ ≤ _ := by gcongr
  have e : ENNReal.ofReal (3 / 4) + (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8)) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [← e, add_assoc] at one
  exact (ENNReal.add_le_add_iff_right (by simp)).mp one

/-- The gain k^(−1+τ/2)/4 over the time k⁴ has probability at least
exp(−16 k³), when the clocks are rarely not calm and the score is typical. -/
theorem gain_low (h : MarkedClocks α P N B) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {k : ℕ}
    (hx : 2808 ≤ (k : ℝ) ^ (1 - τ))
    (hcalm : P {ω | ¬ Calm (N ω) (B ω) k (k ^ 3) (73 * k ^ 4) (73 * shortWin τ k) (shortWin τ k)
      (velocity P N (marks ∘ B) 0) (tol τ k)} ≤ ENNReal.ofReal (1 / 8))
    (hlow : P {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) ((k ^ 3 * k : ℕ) : Time) 0 <
      velocity P N (marks ∘ B) 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5)} ≤ ENNReal.ofReal (1 / 8)) :
    Real.exp (-(16 * (k : ℝ) ^ 3)) ≤ gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 4) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := numbers hτ0 hτ1 hx
  have hk0 : (0 : ℝ) < k := by linarith
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hDK : 73 * shortWin τ k ≤ 73 * k ^ 4 :=
    Nat.mul_le_mul_left 73 (n3.trans (Nat.le_self_pow (by norm_num) k))
  have hδ : 0 ≤ tol τ k := by unfold tol; positivity
  have hw1 : 1 ≤ ⌈(k : ℝ) ^ (1 - τ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have pc := conf_likely h hkpos n2 n3 hDK hδ n4 hcalm hlow
  obtain ⟨lam, hlam⟩ : ∃ lam : Time, (lam : ℝ) = (k : ℝ) ^ (-1 + τ / 2) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by positivity)⟩
  have hT : ((horizon k (k ^ 3) : Time) : ℝ) = ((k ^ 3 * k : ℕ) : ℝ) := by simp [horizon]
  have tb := tube_boost (-(8 * ((73 * k ^ 4 : ℕ) : ℤ))) (16 * (73 * k ^ 4) + 1) h h lam hkpos
    (pow_pos hkpos 3) hw1 (initialLine 0) 0
    (velocity P N (marks ∘ B) 0 * ((k ^ 3 * k : ℕ) : ℝ) - ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5))
  have sf := score_le_flow (-(8 * ((73 * k ^ 4 : ℕ) : ℤ))) (16 * (73 * k ^ 4) + 1) h
    (horizon k (k ^ 3)) (initialLine 0) 0
    (velocity P N (marks ∘ B) 0 * ((k ^ 3 * k : ℕ) : ℝ) - ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) +
      lam * horizon k (k ^ 3) / 2)
  rw [show k ^ 4 = k ^ 3 * k from pow_succ k 3]
  have gp0 : 0 ≤ gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) := measureReal_nonneg
  have incl : P {ω | velocity P N (marks ∘ B) 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) + lam * horizon k (k ^ 3) / 2 ≤
        flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0} ≤
      ENNReal.ofReal (gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k)) := by
    rw [gainProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine measure_mono fun ω hω => ?_
    have hω' : velocity P N (marks ∘ B) 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) + lam * horizon k (k ^ 3) / 2 ≤
        flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (horizon k (k ^ 3)) 0 := hω
    rw [hT, hlam] at hω'
    show (velocity P N (marks ∘ B) 0 + (k : ℝ) ^ (-1 + τ / 2) / 4) * ((k ^ 3 * k : ℕ) : ℝ) ≤
      flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) ((k ^ 3 * k : ℕ) : Time) 0
    linarith only [hω', n5]
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have half : ENNReal.ofReal (1 / 2) ≤
      1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k (k ^ 3) / 8))) := by
    have he : Real.exp (-((lam : ℝ) * horizon k (k ^ 3) / 8)) ≤ 1 / 2 := by
      rw [hT, hlam]
      calc Real.exp (-((k : ℝ) ^ (-1 + τ / 2) * ((k ^ 3 * k : ℕ) : ℝ) / 8))
          ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [n6])
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) e2
    calc ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 - 1 / 2) := by norm_num
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) := ENNReal.ofReal_sub _ (by norm_num)
      _ = 1 - ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_one]
      _ ≤ _ := tsub_le_tsub_left (ENNReal.ofReal_le_ofReal he) 1
  have hE : (lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
      ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k)) ≤ 5 * (k : ℝ) ^ 3 := by
    rw [hlam]
    exact n7
  have step1 : (ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 2)) ^ 2 ≤
      (9 ^ k ^ 3) ^ 2 * (ENNReal.ofReal (gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k)) *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
          ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k))))) := by
    refine (le_trans ?_ tb).trans ?_
    · gcongr
    · gcongr
      exact sf.trans incl
  have hreal : ((3 : ℝ) / 4 * (1 / 2)) ^ 2 ≤
      ((9 : ℝ) ^ k ^ 3) ^ 2 * (gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
        Real.exp ((lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
          ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k)))) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul gp0,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simpa using step1
  have k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h9 : ((9 : ℝ) ^ k ^ 3) ^ 2 ≤ Real.exp (8 * (k : ℝ) ^ 3) := by
    have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have n9 : (9 : ℝ) ≤ Real.exp 4 := by
      rw [e4]
      calc (9 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) e2 4
    calc ((9 : ℝ) ^ k ^ 3) ^ 2 ≤ (Real.exp 4 ^ k ^ 3) ^ 2 := by gcongr
      _ = Real.exp (8 * (k : ℝ) ^ 3) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
  have h3 : Real.exp (-3) ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := by
    have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have n8 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [e3]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e2 3
    calc Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) n8
      _ ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := by norm_num
  have chain : Real.exp (-3) ≤ gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
      Real.exp (13 * (k : ℝ) ^ 3) := by
    calc Real.exp (-3) ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := h3
      _ ≤ _ := hreal
      _ ≤ Real.exp (8 * (k : ℝ) ^ 3) *
          (gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
            Real.exp (5 * (k : ℝ) ^ 3)) := by
          gcongr
      _ = gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
          Real.exp (13 * (k : ℝ) ^ 3) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (13 * (k : ℝ) ^ 3))
  refine le_trans ?_ chain
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [k3])

/-- The upper bound of E:power-cost from its three parts. -/
theorem rateUpper_of_parts {α : unitInterval} (h1 : TypicalScore.{u} α) (h3 : CalmLikely.{u} α)
    (h2 : UpperOfBoost.{u} α) (I : ℝ → ℝ) (hI : RateBasics.{u} α I) : RateUpper I := by
  obtain ⟨n₀, hn₀⟩ := h1
  obtain ⟨τ, hτ0, hτ1, k₀, hk₀⟩ := h3
  obtain ⟨S, mS, Q, hQ, M, A, g⟩ := bits_exist.{u} α
  refine h2 I hI τ 16 hτ0 hτ1 (by norm_num)
    ⟨max (max k₀ n₀) ⌈(2808 : ℝ) ^ (1 / (1 - τ))⌉₊, fun k hk => ⟨S, mS, Q, hQ, M, A, g, ?_⟩⟩
  have hkk : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkn : n₀ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hx : 2808 ≤ (k : ℝ) ^ (1 - τ) := by
    have hc : (2808 : ℝ) ^ (1 / (1 - τ)) ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    calc (2808 : ℝ) = ((2808 : ℝ) ^ (1 / (1 - τ))) ^ (1 - τ) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ (by linarith),
            Real.rpow_one]
      _ ≤ (k : ℝ) ^ (1 - τ) := Real.rpow_le_rpow (by positivity) hc (by linarith)
  have hkk3 : k ≤ k ^ 3 * k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · simp [h0]
    · exact Nat.le_mul_of_pos_left k (pow_pos hp 3)
  exact gain_low g hτ0 hτ1 hx (hk₀ S Q M A g k hkk) (hn₀ S Q M A g (k ^ 3 * k) (hkn.trans hkk3))

end Rate

end TetrominoDeposition.Cell
