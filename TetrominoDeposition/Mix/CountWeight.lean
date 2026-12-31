/-
Le Chen. The powers of the number of near winners as weights of the
sites, and the largest failed level with weights. Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.SiteField
public import TetrominoDeposition.Mix.CountAbsorb
public import TetrominoDeposition.Mix.FailedLevels

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)
open Cell Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- **The largest failed level, with weights.** The test of the level l reads the box
S l × (a l, r]. Suppose all tests above l pass and the clocks lie in Q. Then a redraw of the box l
is bad with probability at most one half, and a redraw that is not bad carries the weight f into
the weight g l. -/
theorem failed_weights {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} (h : MarkedClocks α μ N M) (S : ℕ → Set ℤ)
    (a : ℕ → Time) {r : Time} (har : ∀ l, a l ≤ r) {Φ D : ℕ → Set ClockField} {Q : Set ClockField}
    {f : ClockField → ℝ≥0∞} {g : ℕ → ClockField → ℝ≥0∞}
    (hΦ : ∀ l, IsLocal (strip (S l) (a l) r) (Φ l)) (hD : ∀ l, MeasurableSet (D l))
    (hQ : MeasurableSet Q) (hf : Measurable f) (hg : ∀ l, Measurable (g l))
    (hs : ∑' l, μ {w | clocksOf N M w ∈ Φ l} ≠ ⊤)
    (half : ∀ l, ∀ᵐ w ∂μ, (∀ l', l < l' → clocksOf N M w ∉ Φ l') →
      redrawChance μ N M (S l) (a l) r (D l) (clocksOf N M w) ≤ 1/2)
    (step : ∀ l, ∀ᵐ w ∂(μ.prod μ), clocksOf N M w.1 ∈ Q →
      (∀ l', l < l' → clocksOf N M w.1 ∉ Φ l') →
      redraw (S l) (a l) r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D l →
      f (clocksOf N M w.1) ≤ g l (redraw (S l) (a l) r (clocksOf N M w.1) (clocksOf N M w.2))) :
    ∫⁻ w, (Φ 0 ∩ Q).indicator f (clocksOf N M w) ∂μ ≤
      ∑' l, 2 * (μ {w | clocksOf N M w ∈ Φ l} * ∫⁻ w, g l (clocksOf N M w) ∂μ) := by
  classical
  have m := clocks_meas h
  have mΦ (l) : MeasurableSet (Φ l) := IsLocal.measurableSet (hΦ l)
  let R : ℕ → Set ClockField := fun l => {x | redrawChance μ N M (S l) (a l) r (D l) x ≤ 1/2}
  have mR (l) : MeasurableSet (R l) :=
    measurableSet_le (redrawChance_meas h (S l) (a l) r (hD l)) measurable_const
  let U : ℕ → Set ClockField := fun l => {x | ∀ l', l < l' → x ∉ Φ l'}
  have mU (l) : MeasurableSet (U l) := by
    simp only [U, ofPred_forall]
    exact MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => (mΦ l').compl
  let E : ℕ → Set ClockField := fun l => Φ l ∩ (R l ∩ (U l ∩ Q))
  have mE (l) : MeasurableSet (E l) := (mΦ l).inter ((mR l).inter ((mU l).inter hQ))
  have key (l) : ∫⁻ w, (E l).indicator f (clocksOf N M w) ∂μ ≤
      2 * (μ {w | clocksOf N M w ∈ Φ l} * ∫⁻ w, g l (clocksOf N M w) ∂μ) :=
    level_weight h (har l) hf (hg l) ((mR l).inter ((mU l).inter hQ)) (hD l) (hΦ l)
      (fun x hx => hx.1) (by
        filter_upwards [step l] with w hw hx hn
        exact hw hx.2.2 hx.2.1 hn)
  refine le_trans ?_ (tsum_le_tsum key)
  rw [← lintegral_tsum (f := fun l w => (E l).indicator f (clocksOf N M w)) fun l =>
    ((hf.indicator (mE l)).comp m).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_eventually_notMem hs, ae_all_iff.2 half] with w hw hh
  by_cases hx : clocksOf N M w ∈ Φ 0 ∩ Q
  · obtain ⟨n,hn⟩ := eventually_atTop.1 hw
    have fin : ∃ l, l ≤ n ∧ clocksOf N M w ∈ Φ l := ⟨0,Nat.zero_le _,hx.1⟩
    let l := Nat.findGreatest (fun l => clocksOf N M w ∈ Φ l) n
    have hl : clocksOf N M w ∈ Φ l :=
      Nat.findGreatest_spec (P := fun l => clocksOf N M w ∈ Φ l) (Nat.zero_le n) hx.1
    have top : ∀ l', l < l' → clocksOf N M w ∉ Φ l' := by
      intro l' hl' hb
      rcases le_or_gt l' n with h1 | h1
      · exact Nat.findGreatest_is_greatest hl' h1 hb
      · exact hn l' h1.le hb
    refine le_trans (le_of_eq ?_) (le_tsum _ l)
    rw [indicator_of_mem hx, indicator_of_mem (show clocksOf N M w ∈ E l from
      ⟨hl,hh l top,top,hx.2⟩)]
  · rw [indicator_of_notMem hx]
    exact zero_le

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time}

/-- The weight of the site i: the power j of the number of near winners of y plus d, if some near
winner lies within l of i. -/
def winWeight (T r : Time) (y : ℤ) (h : ℝ) (l d j : ℕ) (i : ℤ) : ClockField → ℝ≥0∞ :=
  siteWeight univ 0 (X.physical r) (X.physical T) y i (h / X.d) l d j

lemma winWeight_meas (T r : Time) (y : ℤ) (h : ℝ) (l d j : ℕ) (i : ℤ) :
    Measurable (winWeight X T r y h l d j i) :=
  siteWeight_meas MeasurableSet.univ _ _ _ _ _ _ _ _ _

/-- The number of near winners read from the field. -/
def winCount (T r : Time) (y : ℤ) (h : ℝ) (x : ClockField) : ℝ≥0∞ :=
  siteCount x (X.physical r) (X.physical T) y (h / X.d)

lemma winCount_meas (T r : Time) (y : ℤ) (h : ℝ) : Measurable (winCount X T r y h) :=
  siteCount_meas _ _ _ _

lemma winCount_sum (y : ℤ) (h : ℝ) (x : ClockField) : winCount X T r y h x =
    ∑' i : ℤ, (siteSet x (X.physical r) (X.physical T) y (h / X.d)).indicator
      (1 : ℤ → ℝ≥0∞) i := by
  rw [winCount, siteCount, ← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1:ℝ≥0∞)]
  rfl

lemma winWeight_eq (y : ℤ) (h : ℝ) (l d j : ℕ) (i : ℤ) (x : ClockField) :
    winWeight X T r y h l d j i x =
      {i : ℤ | ∃ k ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d),
        |i - k| ≤ (l:ℤ)}.indicator (fun _ => (winCount X T r y h x + d) ^ j) i := by
  have e : x ∈ siteGate univ 0 (X.physical r) (X.physical T) y i (h / X.d) l ↔
      i ∈ {i : ℤ | ∃ k ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d),
        |i - k| ≤ (l:ℤ)} := by
    simp only [siteGate, preimage_univ, univ_inter, mem_ofPred_eq]
  unfold winWeight siteWeight
  by_cases hx : x ∈ siteGate univ 0 (X.physical r) (X.physical T) y i (h / X.d) l
  · rw [indicator_of_mem hx, indicator_of_mem (e.1 hx)]
    rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem fun q => hx (e.2 q)]

/-- The weights with l = d = 0 add up to the next power of the number. -/
lemma winWeight_zero (y : ℤ) (h : ℝ) (j : ℕ) (x : ClockField) :
    ∑' i : ℤ, winWeight X T r y h 0 0 j i x = winCount X T r y h x ^ (j+1) := by
  rw [pow_succ', winCount_sum X y h x, ← ENNReal.tsum_mul_right, ← winCount_sum X y h x]
  refine tsum_congr fun i => ?_
  rw [winWeight_eq]
  have e : i ∈ {i : ℤ | ∃ k ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d),
      |i - k| ≤ ((0:ℕ):ℤ)} ↔ i ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d) := by
    constructor
    · rintro ⟨k,hk,hik⟩
      obtain rfl : i = k := by
        have := abs_nonpos_iff.1 (by simpa using hik : |i - k| ≤ 0)
        omega
      exact hk
    · exact fun hi => ⟨i,hi,by simp⟩
  by_cases hi : i ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d)
  · rw [indicator_of_mem (e.2 hi), indicator_of_mem hi, Nat.cast_zero, add_zero, Pi.one_apply,
      one_mul]
  · rw [indicator_of_notMem fun q => hi (e.1 q), indicator_of_notMem hi, zero_mul]

lemma winCount_dich (y : ℤ) (h : ℝ) (x : ClockField) :
    winCount X T r y h x = 0 ∨ 1 ≤ winCount X T r y h x := by
  unfold winCount siteCount
  rcases eq_or_ne (siteSet x (X.physical r) (X.physical T) y (h / X.d)).encard 0 with h0 | h0
  · left; rw [h0]; exact ENat.toENNReal_zero
  · right
    have : (1:ℕ∞) ≤ (siteSet x (X.physical r) (X.physical T) y (h / X.d)).encard :=
      Order.one_le_iff_ne_zero.2 h0
    exact_mod_cast ENat.toENNReal_le.2 this

/-- The sum of the weights over all sites. -/
lemma winWeight_sum (y : ℤ) (h : ℝ) (l d j : ℕ) (x : ClockField) :
    ∑' i : ℤ, winWeight X T r y h l d j i x ≤
      ((2*l+1) * (d+1)^j : ℕ) * winCount X T r y h x ^ (j+1) := by
  classical
  set A := siteSet x (X.physical r) (X.physical T) y (h / X.d) with hA
  set C := winCount X T r y h x with hC
  have one : ∀ i : ℤ, winWeight X T r y h l d j i x ≤
      ∑' k : ℤ, A.indicator (1 : ℤ → ℝ≥0∞) k *
        ((if |i - k| ≤ (l:ℤ) then 1 else 0) * (C + d)^j) := by
    intro i
    rw [winWeight_eq]
    by_cases hi : ∃ k ∈ A, |i - k| ≤ (l:ℤ)
    · obtain ⟨k,hk,hik⟩ := hi
      rw [indicator_of_mem (show i ∈ {i : ℤ | ∃ k ∈ A, |i - k| ≤ (l:ℤ)} from ⟨k,hk,hik⟩)]
      refine le_trans (le_of_eq ?_) (le_tsum _ k)
      rw [indicator_of_mem hk, ite_eq_left hik, Pi.one_apply, one_mul, one_mul]
    · rw [indicator_of_notMem hi]
      exact zero_le
  have ball : ∀ k : ℤ, ∑' i : ℤ, (if |i - k| ≤ (l:ℤ) then (1:ℝ≥0∞) else 0) = (2*l+1 : ℕ) := by
    intro k
    have out : ∀ i ∉ Finset.Icc (k - l) (k + l),
        (if |i - k| ≤ (l:ℤ) then (1:ℝ≥0∞) else 0) = 0 := fun i hi =>
      ite_eq_right fun q => hi (by
        have := abs_le.1 q
        rw [Finset.mem_Icc]
        constructor <;> omega)
    rw [tsum_eq_sum out, Finset.sum_congr rfl fun i hi => ite_eq_left (by
      rw [Finset.mem_Icc] at hi
      rw [abs_le]
      constructor <;> omega), Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  calc _ ≤ ∑' i : ℤ, ∑' k : ℤ, A.indicator (1 : ℤ → ℝ≥0∞) k *
          ((if |i - k| ≤ (l:ℤ) then 1 else 0) * (C + d)^j) := tsum_le_tsum one
    _ = ∑' k : ℤ, A.indicator (1 : ℤ → ℝ≥0∞) k * ((2*l+1 : ℕ) * (C + d)^j) := by
        rw [tsum_comm]
        refine tsum_congr fun k => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ball]
    _ = C * ((2*l+1 : ℕ) * (C + d)^j) := by rw [ENNReal.tsum_mul_right, hC, winCount_sum]
    _ ≤ C * ((2*l+1 : ℕ) * (((d+1 : ℕ):ℝ≥0∞) * C)^j) := by
        rcases winCount_dich X (T := T) (r := r) y h x with h0 | h1
        · rw [← hC] at h0
          rw [h0, zero_mul, zero_mul]
        · rw [← hC] at h1
          refine mul_le_mul_right (mul_le_mul_right (pow_le_pow_left₀ zero_le ?_ j) _) _
          push_cast
          rw [add_mul, one_mul, add_comm]
          exact add_le_add (le_mul_of_one_le_right zero_le h1) le_rfl
    _ = _ := by
        push_cast
        rw [mul_pow]
        ring

/-- The moments of the number read from the field. -/
lemma winCount_moment (hr : r ≤ T) (y : ℤ) (h : ℝ) (j : ℕ) :
    ∫⁻ ω, winCount X T r y h (clocksOf X.N X.B ω) ^ j ∂X.law = winnerMoment X T r y j h := by
  have hrt := phys_mono X hr
  refine lintegral_congr_ae ?_
  filter_upwards [search_event X.clocks.1, FixedCount.sites_ae_finite X.clocks hrt y (h / X.d)]
    with ω hω fin
  change (((siteSet (clocksOf X.N X.B ω) _ _ y _).encard : ℕ∞) : ℝ≥0∞) ^ j = _
  rw [clocksOf, field_siteSet hω.1 hrt (X.B ω) y (h / X.d), ← fin.cast_ncard_eq,
    ENat.toENNReal_coe]
  rfl

/-- The next moment is the sum of the weights. -/
lemma winWeight_moment (hr : r ≤ T) (y : ℤ) (h : ℝ) (j : ℕ) :
    ∑' i : ℤ, ∫⁻ ω, winWeight X T r y h 0 0 j i (clocksOf X.N X.B ω) ∂X.law =
      winnerMoment X T r y (j+1) h := by
  have mc := clocks_meas X.clocks
  rw [← winCount_moment X hr, ← lintegral_tsum (f := fun (i : ℤ) ω =>
    winWeight X T r y h 0 0 j i (clocksOf X.N X.B ω)) fun i =>
      ((winWeight_meas X T r y h 0 0 j i).comp mc).aemeasurable]
  exact lintegral_congr fun ω => winWeight_zero X y h j _

lemma winWeight_moment_le (hr : r ≤ T) (y : ℤ) (h : ℝ) (l d j : ℕ) :
    ∑' i : ℤ, ∫⁻ ω, winWeight X T r y h l d j i (clocksOf X.N X.B ω) ∂X.law ≤
      ((2*l+1) * (d+1)^j : ℕ) * winnerMoment X T r y (j+1) h := by
  have mc := clocks_meas X.clocks
  rw [← winCount_moment X hr, ← lintegral_tsum (f := fun (i : ℤ) ω =>
    winWeight X T r y h l d j i (clocksOf X.N X.B ω)) fun i =>
      ((winWeight_meas X T r y h l d j i).comp mc).aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun ω => winWeight_sum X y h l d j _

end TetrominoDeposition.Mix
