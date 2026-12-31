/-
Le Chen. L:mix-a5, step 1: the gain of one more site at one price, in
sticky units. The dyadic levels below 1/√α cost at most 30 times the time of touches at the
allowance 8. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SpatialMomentsTarget
public import TetrominoDeposition.Mix.PriceCount
public import TetrominoDeposition.Mix.TestFamily
public import TetrominoDeposition.Mix.GoodChangeProof
public import TetrominoDeposition.Cell.IncrementGain
public import TetrominoDeposition.Cell.IncrementEvents

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell Cell.IncrementSupply

universe v

lemma two_real (k : ℕ) : (2:ℝ≥0∞)^k = ENNReal.ofReal (2^k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The levels below 1/d together. -/
lemma low_levels {d : ℝ} (hd : 0 < d) {N : ℕ} (h2 : (2:ℝ)^N * d ≤ 2) {B : ℝ≥0∞} {R : ℕ → ℝ≥0∞}
    (low : ∀ k < N, R k ≤ B) :
    ENNReal.ofReal d * ∑ k ∈ Finset.range N, 12 * 2^k * R k ≤ 24 * B := by
  have g : ∑ k ∈ Finset.range N, (2:ℝ≥0∞)^k ≤ ENNReal.ofReal (2^N) := by
    rw [Finset.sum_congr rfl fun k _ => two_real k,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [geom_sum_eq (by norm_num)]
    linarith
  calc _ ≤ ENNReal.ofReal d * ∑ k ∈ Finset.range N, 12 * 2^k * B := by
        gcongr with k hk
        exact low k (Finset.mem_range.1 hk)
    _ = 12 * (ENNReal.ofReal d * ∑ k ∈ Finset.range N, (2:ℝ≥0∞)^k) * B := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 12 * ENNReal.ofReal 2 * B := by
        gcongr
        refine (mul_le_mul_right g _).trans ?_
        rw [← ENNReal.ofReal_mul hd.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = 24 * B := by rw [ENNReal.ofReal_ofNat]; norm_num

/-- One level from 1/d on. -/
lemma high_level {d : ℝ} (hd : 0 < d) {N : ℕ} (h2 : (2:ℝ)^N * d ≤ 2) (n : ℕ) {R Q : ℝ≥0∞}
    (h : R ≤ Q) : ENNReal.ofReal d * (12 * 2^(n+N) * R) ≤ 24 * 2^n * Q := by
  have g : ENNReal.ofReal d * 2^N ≤ 2 := by
    rw [two_real, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ = 12 * 2^n * (ENNReal.ofReal d * 2^N) * R := by rw [pow_add]; ring
    _ ≤ 12 * 2^n * 2 * Q := by gcongr
    _ = _ := by ring

/-- The levels below 1/d together, and the levels from 1/d on one by one. -/
lemma level_split {d : ℝ} (hd : 0 < d) {N : ℕ} (h2 : (2:ℝ)^N * d ≤ 2) {A B : ℝ≥0∞}
    {R Q : ℕ → ℝ≥0∞} (hA : A ≤ B) (low : ∀ k < N, R k ≤ B) (high : ∀ n, R (n+N) ≤ Q n) :
    ENNReal.ofReal d * (6 * A + ∑' k : ℕ, 12 * 2^k * R k) ≤
      (ENNReal.ofReal d * 6 + 24) * B + ∑' n : ℕ, 24 * 2^n * Q n := by
  have s : ∑' k : ℕ, 12 * 2^k * R k = ∑ k ∈ Finset.range N, 12 * 2^k * R k +
      ∑' n : ℕ, 12 * 2^(n+N) * R (n+N) :=
    (Summable.sum_add_tsum_nat_add' (f := fun k => 12 * 2^k * R k) CompleteLattice.summable).symm
  rw [s, mul_add, mul_add, ← add_assoc, add_mul]
  refine add_le_add (add_le_add ?_ (low_levels hd h2 low)) ?_
  · rw [← mul_assoc]
    gcongr
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n => high_level hd h2 n (high n)

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

/-- At some winner at the cut one of the four bonds is larger than z, in sticky units. -/
def roughWin (T r : ℝ) (m : ℕ) (a : ℤ) (z : ℝ) : Set S :=
  {ω | ∃ i : ℤ, total (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i =
      ((best (X.N ω) (marks (X.B ω)) (X.physical T) m a : ℝ) : WithBot ℝ) ∧
    z < X.d * (1 + bonds (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i)}

lemma contact_grow {n : Counts} {b : Marks} {t s : Time} {y a : ℤ} {h h' : ℝ} (hh : h ≤ h')
    (H : Contact n b t s y a h) : Contact n b t s y a h' :=
  ⟨(WithBot.coe_le_coe.2 (by linarith)).trans H.1,(WithBot.coe_le_coe.2 (by linarith)).trans H.2⟩

/-- The excess in sticky units is √α times the physical excess. -/
lemma excess_scale (T : ℝ) (m : ℕ) (a : ℤ) : priceExcess X T m a =
    X.d * FlatIncrements.excess X.law X.N X.B (X.physical T) m a := by
  unfold priceExcess FlatIncrements.excess
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [gap_diff, ← mul_sub, mul_max_of_nonneg _ _ (unit_pos X).le, mul_zero]

/-- **Step 1 of L:mix-a5.** One more site adds to the excess at the price √α a at most the time of
touches at 8 and the times of the rough touches at the sticky levels 2^n. -/
theorem gain_levels (hT : X.α ≤ T) (hm : 1 ≤ m) (a : ℤ) :
    ENNReal.ofReal (priceExcess X T (m+1) a - priceExcess X T m a) ≤
      30 * (∫⁻ r in Ioc 0 T, X.law (touches X T r m a 8)) +
      ∑' n : ℕ, 24 * 2^n * ∫⁻ r in Ioc 0 T,
        X.law (touches X T r m a (16 * 2^n) ∩ roughWin X T r m a (2^n)) := by
  have hd := unit_pos X
  have hd1 := mesh_le_one X
  have hα : (0:ℝ) < X.α := X.pos
  have hT0 : 0 ≤ T := hα.le.trans hT
  obtain ⟨N,h1,h2⟩ := next_scale (D := 1 / X.d) ((one_le_div hd).2 hd1)
  have h1' : 1 ≤ 2^N * X.d := by rwa [div_le_iff₀ hd] at h1
  have h2' : 2^N * X.d ≤ 2 := by
    rwa [mul_one_div, le_div_iff₀ hd] at h2
  -- the physical time becomes the sticky time
  have clock (E : Time → Set S) : (intensity X.α true : ℝ≥0∞) *
      ∫⁻ s in Ioc (0:ℝ) (X.physical T : ℝ), X.law (E s.toNNReal) =
        ∫⁻ r in Ioc 0 T, X.law (E (X.physical r)) := by
    have e := NearTie.sticky_time (f := fun s => X.law (E s.toNNReal)) hα 0 T
    rw [zero_div, ← physical_cast X hT0] at e
    refine Eq.trans ?_ e
    congr 1
    simp only [intensity, ite_true, ENNReal.ofReal]
    exact congrArg _ (NNReal.coe_injective (by rw [Real.coe_toNNReal _ hα.le]; rfl))
  have g := (Competition.excess_gain X.clocks (X.physical T) m hm a).trans (mul_le_mul_right
    (Competition.gain_paid X.clocks (X.physical T) m (by exact_mod_cast hm) a) _)
  rw [excess_scale, excess_scale, ← mul_sub, ENNReal.ofReal_mul hd.le]
  refine (mul_le_mul_right g _).trans ?_
  rw [mul_add, mul_left_comm _ (6:ℝ≥0∞), clock fun s =>
    {ω | Contact (X.N ω) (marks (X.B ω)) (X.physical T) s m a 4}, ← ENNReal.tsum_mul_left]
  simp_rw [mul_left_comm (intensity X.α true : ℝ≥0∞)]
  have q (k : ℕ) := clock fun s =>
    {ω | Contact (X.N ω) (marks (X.B ω)) (X.physical T) s m a (8*2^k) ∧
      ∃ i : ℤ, total (X.N ω) (marks (X.B ω)) (X.physical T) s m a i =
          ((best (X.N ω) (marks (X.B ω)) (X.physical T) m a : ℝ) : WithBot ℝ) ∧
        2^k < 1 + bonds (X.N ω) (marks (X.B ω)) (X.physical T) s m a i}
  simp_rw [q]
  refine (level_split hd h2' (B := ∫⁻ r in Ioc 0 T, X.law (touches X T r m a 8))
    (Q := fun n => ∫⁻ r in Ioc 0 T,
      X.law (touches X T r m a (16 * 2^n) ∩ roughWin X T r m a (2^n))) ?_ ?_ ?_).trans ?_
  · refine lintegral_mono fun r => measure_mono fun ω hω => contact_grow ?_ hω
    rw [le_div_iff₀ hd]; linarith
  · intro k hk
    refine lintegral_mono fun r => measure_mono fun ω hω => contact_grow ?_ hω.1
    have g1 : (2:ℝ)^(k+1) ≤ 2^N := pow_le_pow_right₀ one_le_two hk
    have g2 := mul_le_mul_of_nonneg_right g1 hd.le
    rw [pow_succ] at g2
    rw [le_div_iff₀ hd]; linarith
  · intro n
    have p : (0:ℝ) < 2^n := by positivity
    refine lintegral_mono fun r => measure_mono fun ω hω => ⟨contact_grow ?_ hω.1,?_⟩
    · rw [le_div_iff₀ hd, pow_add]; nlinarith
    · obtain ⟨-,i,hi,hb⟩ := hω
      refine ⟨i,hi,?_⟩
      have g1 := mul_lt_mul_of_pos_left hb hd
      rw [pow_add] at g1
      nlinarith
  · refine add_le_add (mul_le_mul_left ?_ _) le_rfl
    have h6 : ENNReal.ofReal X.d ≤ 1 := ENNReal.ofReal_le_one.2 hd1
    calc ENNReal.ofReal X.d * 6 + 24 ≤ 1 * 6 + 24 := by gcongr
      _ = 30 := by norm_num

end TetrominoDeposition.Mix
