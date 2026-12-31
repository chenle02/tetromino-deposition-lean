/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ AbsorbPowers,
AbsorbCost, Absorb, AbsorbInduct, Family.
-/
module

public import TetrominoDeposition.Cell.SlabTarget
public import Mathlib.Tactic.Linarith
public import TetrominoDeposition.Cell.FixedCountClosure
public import TetrominoDeposition.Cell.PairedContactsAbsorb
public import TetrominoDeposition.Cell.PricedAbsorb
public import TetrominoDeposition.Sh.UprightContacts.Core.Expect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- D. Choose ρ = 4β before the slab lengths. Once those lengths return a saving lam, choose the
new saving and the redraw loss. -/
lemma choose_powers {η₀ cap : ℝ} (hη₀ : 0 < η₀) (hcap : 0 < cap) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < cap ∧
      ∀ lam : ℝ, 0 < lam → ∃ η ω : ℝ, 0 < η ∧ η < 1 ∧
        0 < ω ∧ ω < η ∧ ω < lam / 4 ∧
        max (1 - lam) ((1 + ρ) * (1 - η₀)) < 1 - η := by
  obtain ⟨ρ, hρ, h⟩ := exists_between (lt_min hcap hη₀)
  obtain ⟨hc, hρ'⟩ := lt_min_iff.mp h
  refine ⟨ρ, hρ, hc, fun lam hl => ?_⟩
  let q := max (1 - lam) ((1 + ρ) * (1 - η₀))
  have hq : q < 1 := max_lt (sub_lt_self _ hl) (by nlinarith [mul_pos hρ hη₀])
  obtain ⟨η, he, hη⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hq))
  obtain ⟨he', hq'⟩ := lt_min_iff.mp hη
  obtain ⟨ω, hw, hω⟩ := exists_between (lt_min he (show 0 < lam / 4 by positivity))
  obtain ⟨hw', hw''⟩ := lt_min_iff.mp hω
  exact ⟨η, ω, he, he', hw, hw', hw'', show q < 1 - η by linarith⟩

/-- The lower gain b ≥ x^(-ρ) converts the slab length to the
allowance used by the preceding moment. -/
lemma slab_argument {I : ℝ → ℝ} {ρ lam L C x b B K : ℝ} {w ℓ : ℕ}
    (hl : Cell.Slab.Lengths I ρ lam L C x b w ℓ) (hx : 1 ≤ x)
    (hB : 0 ≤ B) (hK : B * (2 * L) ≤ K) :
    B * ℓ ≤ K * x ^ (1 + ρ) := by
  obtain ⟨_, _, hb, _, _, _, _, hu, _⟩ := hl
  have h0 : 0 < x := zero_lt_one.trans_le hx
  have hmul : 1 ≤ x ^ ρ * b := by
    calc
      1 = x ^ ρ * x ^ (-ρ) := by
        rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
      _ ≤ x ^ ρ * b := mul_le_mul_of_nonneg_left hb (by positivity)
  calc
    B * ℓ ≤ B * ((x ^ ρ * b) * ℓ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hmul) hB
    _ = B * x ^ ρ * (b * ℓ) := by ring
    _ ≤ B * x ^ ρ * (2 * L * x) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = B * (2 * L) * x ^ (1 + ρ) := by
      rw [Real.rpow_add h0, Real.rpow_one]
      ring
    _ ≤ K * x ^ (1 + ρ) := mul_le_mul_of_nonneg_right hK (by positivity)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- The rescaled preceding moment fits a power p when
(1+ρ)(1−η₀) ≤ p. The factor 1+ρ also controls the constant factor K. -/
lemma previous_cost {K K₀ ρ η₀ p δ : ℝ}
    (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀) (hρ : 0 < ρ) (hη₀ : η₀ < 1) (hp : 0 < p)
    (hδ : δ ≤ p) (hgap : (1 + ρ) * (1 - η₀) ≤ p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (G : ℝ → ℝ≥0∞),
      (∀ y, 1 ≤ y → G y ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * y ^ (1 - η₀)))) →
      ∀ x : ℝ, 1 ≤ x →
        ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x^δ)) * G (K * x ^ (1 + ρ)) ≤
          ENNReal.ofReal (L * Real.exp (L * x^p)) := by
  obtain ⟨L, hL, hc⟩ := Cell.FixedCount.good_cost hK hK hK₀ hp hδ
  refine ⟨max 1 L, le_max_left _ _, fun G hG x hx => ?_⟩
  have hx0 := zero_le_one.trans hx
  have hp' : 1 - η₀ ≤ p := le_trans
    (le_mul_of_one_le_left (sub_nonneg.mpr hη₀.le) (by linarith : 1 ≤ 1 + ρ)) hgap
  have hy := one_le_mul_of_one_le_of_one_le hK
    (Real.one_le_rpow hx (by linarith : 0 ≤ 1 + ρ))
  have hs : (K * x ^ (1 + ρ)) ^ (1 - η₀) ≤ (K * x) ^ p := by
    rw [Real.mul_rpow (zero_le_one.trans hK) (by positivity),
      Real.mul_rpow (zero_le_one.trans hK) hx0, ← Real.rpow_mul hx0]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hp')
      (Real.rpow_le_rpow_of_exponent_le hx hgap) (by positivity) (by positivity)
  have hv : G (K * x ^ (1 + ρ)) ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * (K*x)^p)) :=
    (hG _ hy).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hK₀)))
      (zero_le_one.trans hK₀)))
  have hG1 : G (K * x ^ (1 + ρ)) ≤ 1 + G (K * x ^ (1 + ρ)) :=
    le_add_of_nonneg_left bot_le
  refine (mul_le_mul_right hG1 _).trans ((hc x _ hx hv).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (le_max_right _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (Real.exp_nonneg _) (zero_le_one.trans (le_max_left _ _))

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- Only the starting cutoff may depend on the duration. For large x use
(2x+1)t ≤ x³, then save one extra power of x to pay for the prefactor. -/
lemma start_bound {p L t : ℝ} (hp : 0 < p) (hL : 1 ≤ L) (ht : 0 ≤ t) (j : ℕ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x : ℝ, U ≤ x →
      ENNReal.ofReal ((2 * x + 1) * t) ^ j ≤ ENNReal.ofReal (L * Real.exp (L * x ^ p)) := by
  obtain ⟨R, _, he⟩ := Cell.FixedCount.power_exp (zero_lt_one.trans_le hL) hp (3*j+1)
  refine ⟨max 3 (max t R), (by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨h₃, h'⟩ := max_le_iff.mp hx
  obtain ⟨ht', hR⟩ := max_le_iff.mp h'
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hbase : (2 * x + 1) * t ≤ x ^ (3 : ℕ) := by
    calc
      _ ≤ x ^ (2 : ℕ) * x := mul_le_mul (by nlinarith) ht' ht (by positivity)
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (by positivity) hbase j).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_nonneg _) hL)
  apply le_of_mul_le_mul_right _ hx0
  rw [← pow_succ]
  exact (he x hx1).trans ((mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)).trans_eq
    (mul_comm _ _))

/-- The constant is uniform over the duration and all choices giving the
same scalar recurrence. Take F and G to be successive contact moments.
The tail includes the dyadic cutoff x ≤ D 2^l. -/
lemma uniform {K K₀ A D c H ρ lam η₀ η ω : ℝ}
    (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀) (hA : 0 < A) (hD : 0 < D)
    (hc : 0 < c) (hH : 1 ≤ H) (hρ : 0 < ρ) (hη₀ : η₀ < 1)
    (hη : η < 1) (hω : ω < η)
    (hgap : max (1 - lam) ((1 + ρ) * (1 - η₀)) < 1 - η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F G : ℝ → ℝ≥0∞) (t : ℝ) (j : ℕ), 0 ≤ t → Monotone F →
      (∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j) →
      (∀ y, 1 ≤ y → G y ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * y ^ (1 - η₀)))) →
      (∀ x, H ≤ x →
        F x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          G (K * x ^ (1 + ρ)) + Cell.FixedCount.tail F A D c (1 - ω) x) →
      ∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal (C * Real.exp (C * x ^ (1 - η))) := by
  obtain ⟨hδ, hq⟩ := max_lt_iff.mp hgap
  have hp := sub_pos.mpr hη
  obtain ⟨L, hL, cost⟩ := previous_cost hK hK₀ hρ hη₀ hp hδ.le hq.le
  obtain ⟨C, hC, absorb⟩ := Cell.PairedBound.absorb hA hD hc hp
    (show 1 - η < 1 - ω by linarith) hL hH
  refine ⟨C, hC, fun F G t j ht hm hF hG hr => ?_⟩
  obtain ⟨U, hU, hu⟩ := start_bound hp hL ht j
  have h := absorb F 1 U zero_le_one hU hm
  simp only [mul_one] at h
  refine h (fun x hx => (hF x (hU.trans hx)).trans (hu x hx)) ?_
  intro x hx
  exact (hr x hx).trans (add_le_add (cost G hG x (hH.trans hx)) le_rfl)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- The index can carry the clock space, duration and both lists.
Only the polynomial domination may have a different coefficient at
each index. All the recurrence constants precede the index. -/
lemma all_orders {ι : Type*} (F : ι → ℕ → ℝ → ℝ≥0∞)
    (zero : ∀ i x, 1 ≤ x → F i 0 x = 1)
    (mono : ∀ i j, Monotone (F i j))
    (cap : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ ∀ (j : ℕ) (x : ℝ), 1 ≤ x →
      F i j x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j)
    (step : ∀ j : ℕ, 1 ≤ j → ∃ ρcap : ℝ, 0 < ρcap ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρcap → ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ ω : ℝ, 0 < ω → ω < lam / 4 →
      ∃ K A D c H : ℝ, 1 ≤ K ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ i x, H ≤ x →
        F i j x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          F i (j - 1) (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (F i j) A D c (1 - ω) x) :
    ∀ j : ℕ, ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 1 ≤ C ∧
      ∀ i x, 1 ≤ x → F i j x ≤ ENNReal.ofReal (C * Real.exp (C * x ^ (1 - η))) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1/2, 1, by norm_num, by norm_num, le_rfl, fun i x hx => ?_⟩
    rw [zero i x hx, one_mul, one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  | succ j ih =>
    obtain ⟨η₀, K₀, hη₀, he₀, hK₀, prev⟩ := ih
    obtain ⟨b, hb, choices⟩ := step (j + 1) (Nat.succ_pos j)
    obtain ⟨ρ, hρ, hb', powers⟩ := choose_powers hη₀ hb
    obtain ⟨lam, hl, _, recu⟩ := choices ρ hρ hb'
    obtain ⟨η, ω, hη, he, hω, hw, hw', hg⟩ := powers lam hl
    obtain ⟨K, A, D, c, H, hK, hA, hD, hc, hH, hr⟩ := recu ω hω hw'
    obtain ⟨C, hC, hu⟩ := uniform hK hK₀ hA hD hc hH hρ he₀ he hw hg
    refine ⟨η, C, hη, he, hC, fun i => ?_⟩
    obtain ⟨t, ht, hd⟩ := cap i
    exact hu (F i (j + 1)) (F i j) t (j + 1) ht (mono i (j + 1)) (hd (j + 1)) (prev i) (hr i)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

universe u

/-- All data after the constants, excluding the allowance. -/
structure Sample where
  Ω : Type u
  space : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  N : Ω → Counts
  hc : Clocks P N
  t : Time
  ht : 0 < t
  A : Sources
  B : Sources
  sep : Separated A B

attribute [local instance] Sample.space Sample.prob

def Sample.M (X : Sample) : ℕ → ℝ → ℝ≥0∞ :=
  moment X.P X.N X.t X.A X.B

/-- The cutoffs and polynomial in the recursion are chosen before the sample.
Only the direct counting bound carries the particular duration. -/
lemma of_recurrence (hp : PathMaxima) (hs : ScoreMaxima)
    (step : ∀ j : ℕ, 1 ≤ j → ∃ ρcap : ℝ, 0 < ρcap ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρcap → ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ ω : ℝ, 0 < ω → ω < lam / 4 →
      ∃ K A D c H : ℝ, 1 ≤ K ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (X : Sample.{u}) (x : ℝ), H ≤ x →
        X.M j x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          X.M (j - 1) (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (X.M j) A D c (1 - ω) x) :
    IntegerMoments.{u} := by
  have hzero : ∀ (X : Sample.{u}) (h : ℝ), 1 ≤ h → X.M 0 h = 1 :=
    fun X h _ => moment_zero (P := X.P) (N := X.N) X.t X.A X.B h
  have hmono : ∀ (X : Sample.{u}) (j : ℕ), Monotone (X.M j) :=
    fun X j => moment_mono X.P X.N X.t X.A X.B j
  have hcap : ∀ X : Sample.{u}, ∃ t : ℝ, 0 ≤ t ∧ ∀ (j : ℕ) (x : ℝ), 1 ≤ x →
      X.M j x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j := by
    intro X
    exact ⟨X.t, X.t.coe_nonneg, fun j _ hx =>
      moment_bound hp hs X.hc X.t X.sep j (zero_le_one.trans hx)⟩
  intro j _
  obtain ⟨η,C,hη,he,hC,h⟩ := Absorb.all_orders Sample.M hzero hmono hcap step j
  refine ⟨η,C,hη,he,zero_lt_one.trans_le hC,?_⟩
  intro Ω m P hP N hc t ht A B hAB x hx
  exact ⟨contact_null hp hs hc t A B x, contactTime_ae hp hs hc t A B x,
    h ⟨Ω,m,P,hP,N,hc,t,ht,A,B,hAB⟩ x hx⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
