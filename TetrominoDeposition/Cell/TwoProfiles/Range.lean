/-
Le Chen. The difference of the two profiles against the initial range. Book, Chapter 15: the
difference lies between the extreme initial heights on the search.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Means
public import TetrominoDeposition.Cell.SpatialOscillationTarget
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Depth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

/-- The initial increments seen from k within distance 4d, summed. -/
def osc (X : Profile ℝ) (k : ℤ) (d : ℕ) : ℝ :=
  ∑ z ∈ Finset.Icc (-(4 * d : ℤ)) (4 * d), |X (k + z) - X k|

lemma osc_nonneg (X : Profile ℝ) (k : ℤ) (d : ℕ) : 0 ≤ osc X k d :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma osc_meas (k : ℤ) (d : ℕ) : Measurable (fun X : Profile ℝ => osc X k d) :=
  Finset.measurable_sum _ fun z _ =>
    continuous_abs.measurable.comp ((measurable_pi_apply (k + z)).sub (measurable_pi_apply k))

lemma le_osc (X : Profile ℝ) {k y : ℤ} {d : ℕ} (h : |y - k| ≤ 4 * (d : ℤ)) :
    |X y - X k| ≤ osc X k d := by
  have hz : y - k ∈ Finset.Icc (-(4 * d : ℤ)) (4 * d) := Finset.mem_Icc.mpr (abs_le.mp h)
  have := Finset.single_le_sum (f := fun z => |X (k + z) - X k|)
    (fun _ _ => abs_nonneg _) hz
  simpa [osc] using this

/-- Without a chain of d launches, the evolved profile differs from flat data
by the initial value at the site up to the initial increments in range. -/
lemma difference_range {n : Counts} (hn : good n) (b : Marks) {t : Time} {k : ℤ} {d : ℕ}
    (hc : ¬chain n 0 d k (Ioc 0 t)) (X : Profile ℝ) :
    |flow realStep n b 0 X t k - flow realStep n b 0 0 t k - X k| ≤ osc X k d := by
  let Y : Profile ℝ := fun y => if |y - k| ≤ 4 * (d : ℤ) then X y else X k
  have hY : ∀ y, |Y y - X k| ≤ osc X k d := fun y => by
    by_cases h : |y - k| ≤ 4 * (d : ℤ)
    · simp only [Y, h, ite_true]; exact le_osc X h
    · simp only [Y, h, ite_false, sub_self, abs_zero]; exact osc_nonneg X k d
  have he : flow realStep n b 0 X t k = flow realStep n b 0 Y t k :=
    local_flow reads_real hn b 0 t (zero_le (a := t)) k d hc n b X Y hn
      (fun y h => by simp only [Y, h, ite_true]) (fun _ _ _ _ _ => Iff.rfl) t
      ⟨zero_le (a := t), le_rfl⟩
  have m1 := profile_max (b := b) (s := 0) (t := t) (y := k) hn Y
  have m0 := profile_max (b := b) (s := 0) (t := t) (y := k) hn 0
  obtain ⟨⟨p, hp, e1⟩, u1⟩ := m1
  obtain ⟨⟨r, hr, e0⟩, u0⟩ := m0
  have h1 := u0 (mem_image_of_mem (Cell.offer 0) hp)
  have h2 := u1 (mem_image_of_mem (Cell.offer Y) hr)
  simp only [Cell.offer, Pi.zero_apply, zero_add] at e1 e0 h1 h2
  have a1 := abs_le.mp (hY p.2.1)
  have a2 := abs_le.mp (hY r.2.1)
  rw [he, abs_le]
  constructor <;> linarith

variable {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ]

/-- Second moments of the initial increments, from the fourth moments. -/
lemma increment_sq {K : ℕ → ℝ} (hK : SpatialMoments σ id K) (y z : ℤ) :
    Integrable (fun X : Profile ℝ => (X (y + z) - X y) ^ 2) σ ∧
      (∫ X, (X (y + z) - X y) ^ 2 ∂σ) ≤ 1 + |K 4| * (z:ℝ) ^ 2 := by
  have key : ∀ (y : ℤ) (m : ℕ), 1 ≤ m →
      Integrable (fun X : Profile ℝ => (X (y + m) - X y) ^ 2) σ ∧
      (∫ X, (X (y + m) - X y) ^ 2 ∂σ) ≤ 1 + |K 4| * (m:ℝ) ^ 2 := by
    intro y m hm
    obtain ⟨-, hi, hle⟩ := hK 4 le_rfl y m hm
    simp only [id, Nat.cast_ofNat] at hi hle
    have e : ∀ a : ℝ, |a| ^ (4:ℝ) = a ^ 4 := fun a => by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      exact (show Even 4 by decide).pow_abs a
    have es : (Real.sqrt m) ^ (4:ℝ) = (m:ℝ) ^ 2 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
        show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)]
    simp only [e] at hi hle
    rw [es] at hle
    have hm : Measurable (fun X : Profile ℝ => (X (y + m) - X y) ^ 2) :=
      ((measurable_pi_apply (y + (m:ℤ))).sub (measurable_pi_apply y)).pow_const 2
    have hR : Integrable (fun X : Profile ℝ => 1 + (X (y + m) - X y) ^ 4) σ :=
      (integrable_const 1).add hi
    have hp : ∀ X : Profile ℝ, (X (y + m) - X y) ^ 2 ≤ 1 + (X (y + m) - X y) ^ 4 := fun X => by
      nlinarith [sq_nonneg ((X (y + m) - X y) ^ 2 - 1)]
    have h2 : Integrable (fun X : Profile ℝ => (X (y + m) - X y) ^ 2) σ :=
      hR.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp X)
    refine ⟨h2, (integral_mono h2 hR hp).trans ?_⟩
    rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
    have : K 4 * (m:ℝ) ^ 2 ≤ |K 4| * (m:ℝ) ^ 2 := by gcongr; exact le_abs_self _
    linarith
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z by omega)
    have h := key (y + z) m (by omega)
    have e : ∀ X : Profile ℝ, (X (y + z + (m:ℤ)) - X (y + z)) ^ 2 = (X (y + z) - X y) ^ 2 :=
      fun X => by rw [show y + z + (m:ℤ) = y by omega]; ring
    have ez : (z:ℝ) ^ 2 = (m:ℝ) ^ 2 := by
      have : (z:ℝ) = -(m:ℝ) := by
        have h' : z = -(m:ℤ) := by omega
        rw [h']; push_cast; ring
      rw [this]; ring
    simp only [e] at h
    rwa [ez]
  · simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
    exact_mod_cast key y m (by omega)

/-- The squared range costs at most a fourth power of the depth. -/
lemma osc_sq {K : ℕ → ℝ} (hK : SpatialMoments σ id K) (k : ℤ) (d : ℕ) :
    ∫⁻ X, ENNReal.ofReal (osc X k d ^ 2) ∂σ ≤
      ENNReal.ofReal (1024 * (1 + |K 4|) * ((d:ℝ) + 1) ^ 4) := by
  set I := Finset.Icc (-(4 * d : ℤ)) (4 * d) with hI
  have hcard : (I.card : ℝ) = 8 * d + 1 := by
    rw [hI, Int.card_Icc]
    have : (4 * (d:ℤ) + 1 - -(4 * (d:ℤ))).toNat = 8 * d + 1 := by omega
    rw [this]; push_cast; ring
  have hR : Integrable (fun X : Profile ℝ => (I.card:ℝ) * ∑ z ∈ I, (X (k + z) - X k) ^ 2) σ :=
    (integrable_finsetSum _ fun z _ => (increment_sq hK k z).1).const_mul _
  have hle : ∀ X : Profile ℝ, osc X k d ^ 2 ≤ (I.card:ℝ) * ∑ z ∈ I, (X (k + z) - X k) ^ 2 :=
    fun X => by
      have := sq_sum_le_card_mul_sum_sq (s := I) (f := fun z => |X (k + z) - X k|)
      simpa only [osc, sq_abs] using this
  have h1 : (∫ X, (I.card:ℝ) * ∑ z ∈ I, (X (k + z) - X k) ^ 2 ∂σ) ≤
      1024 * (1 + |K 4|) * ((d:ℝ) + 1) ^ 4 := by
    rw [integral_const_mul, integral_finsetSum _ fun z _ => (increment_sq hK k z).1]
    have h2 : ∀ z ∈ I, (∫ X, (X (k + z) - X k) ^ 2 ∂σ) ≤ (1 + |K 4|) * (16 * ((d:ℝ) + 1) ^ 2) := by
      intro z hz
      refine (increment_sq hK k z).2.trans ?_
      have hz1 : |(z:ℝ)| ≤ 4 * d := by
        rw [abs_le]
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp hz
        exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
      have hz2 : (z:ℝ) ^ 2 ≤ (4 * d) ^ 2 := by
        rw [← sq_abs]; gcongr
      have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
      have hz3 : (z:ℝ) ^ 2 ≤ 16 * ((d:ℝ) + 1) ^ 2 := by nlinarith
      have h16 : (1:ℝ) ≤ 16 * ((d:ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hz3 (abs_nonneg (K 4))]
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h3
    rw [hcard]
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have h8 : (8 * (d:ℝ) + 1) ^ 2 ≤ 64 * ((d:ℝ) + 1) ^ 2 := by nlinarith
    calc (8 * (d:ℝ) + 1) * ∑ z ∈ I, (∫ X, (X (k + z) - X k) ^ 2 ∂σ)
        ≤ (8 * (d:ℝ) + 1) * ((8 * d + 1) * ((1 + |K 4|) * (16 * ((d:ℝ) + 1) ^ 2))) := by gcongr
      _ = (8 * (d:ℝ) + 1) ^ 2 * ((1 + |K 4|) * (16 * ((d:ℝ) + 1) ^ 2)) := by ring
      _ ≤ 64 * ((d:ℝ) + 1) ^ 2 * ((1 + |K 4|) * (16 * ((d:ℝ) + 1) ^ 2)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ X, ENNReal.ofReal (osc X k d ^ 2) ∂σ
      ≤ ∫⁻ X, ENNReal.ofReal ((I.card:ℝ) * ∑ z ∈ I, (X (k + z) - X k) ^ 2) ∂σ :=
        lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hle X)
    _ = ENNReal.ofReal (∫ X, (I.card:ℝ) * ∑ z ∈ I, (X (k + z) - X k) ^ 2 ∂σ) :=
        (ofReal_integral_eq_lintegral_ofReal hR (Filter.Eventually.of_forall fun X => by
          positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h1

/-- Chains longer than 192 t have probability at most 2^{-d}. -/
lemma chain_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : DepthBound P N) (t : Time) (k : ℤ) {d : ℕ}
    (hd : 192 * (t:ℝ) ≤ d) (hd1 : 1 ≤ d) :
    P.real {ω | chain (N ω) 0 d k (Ioc 0 t)} ≤ (1 / 2) ^ d := by
  refine (h 0 t (zero_le (a := t)) k d hd1).2.trans ?_
  have h1 := Real.pow_div_factorial_le_exp (96 * (t:ℝ)) (by positivity) d
  have h2 : Real.exp (96 * (t:ℝ)) ≤ 2 ^ d := by
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      have h5 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp (96 * (t:ℝ)) ≤ Real.exp (d * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 2) ^ d := Real.exp_natCast_mul _ _
      _ ≤ 2 ^ d := by gcongr
  have e : (24 * ((t:ℝ) - (0:Time))) ^ d / d.factorial =
      (1 / 4) ^ d * ((96 * (t:ℝ)) ^ d / d.factorial) := by
    rw [mul_div_assoc', ← mul_pow]; congr 2; push_cast; ring
  rw [e]
  calc (1 / 4 : ℝ) ^ d * ((96 * (t:ℝ)) ^ d / d.factorial) ≤ (1 / 4) ^ d * 2 ^ d := by
        gcongr; exact h1.trans h2
    _ = (1 / 2) ^ d := by rw [← mul_pow]; norm_num

end TetrominoDeposition.Cell.TwoProfiles
