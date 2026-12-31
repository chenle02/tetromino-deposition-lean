/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ AbsorbScale,
AccumulateBudget, BadBudget, Accumulate, AccumulateStep, AccumulateScaled.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.AbsorbPowers
public import TetrominoDeposition.Sh.UprightContacts.Core.Expect
public import TetrominoDeposition.Cell.FixedCountAbsorb
public import TetrominoDeposition.Sh.UprightContacts.Core.Mark

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- Enlarge a single constant before choosing the slab or the allowance.
The first bound pays for the gain cost and the second for the length. -/
def enlarged (K C L : ℝ) : ℝ := max K (max (K * C) (K * (2 * L)))

lemma enlarged_one {K : ℝ} (hK : 1 ≤ K) (C L : ℝ) : 1 ≤ enlarged K C L :=
  hK.trans (le_max_left _ _)

/-- Both occurrences of the slab length have uniform power bounds.
One can take a still larger common constant U. -/
lemma rescale {I : ℝ → ℝ} {ρ lam L C x b K U : ℝ} {w ℓ : ℕ}
    {G : ℝ → ℝ≥0∞} (hG : Monotone G)
    (hl : Cell.Slab.Lengths I ρ lam L C x b w ℓ) (hx : 1 ≤ x)
    (hK : 1 ≤ K) (hU : enlarged K C L ≤ U) :
    ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * ℓ * I b)) * G (K * ℓ) ≤
      ENNReal.ofReal (U * (1 + x)^U * Real.exp (U * x ^ (1 - lam))) * G (U * x ^ (1 + ρ)) := by
  obtain ⟨hku, rest⟩ := max_le_iff.mp hU
  obtain ⟨hcu, hlu⟩ := max_le_iff.mp rest
  have hlen := slab_argument hl hx (zero_le_one.trans hK) hlu
  have hcost : K * ℓ * I b ≤ U * x ^ (1 - lam) := by
    have hrate : (ℓ : ℝ) * I b ≤ C * x ^ (1 - lam) := hl.2.2.2.2.2.2.2.2.2
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hrate (zero_le_one.trans hK)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcu (by positivity)
  have hpow : (1 + x)^K ≤ (1 + x)^U :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hku
  refine (mul_le_mul_right (hG hlen) _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hu : 0 ≤ U := (zero_le_one.trans hK).trans hku
  exact mul_le_mul (mul_le_mul hku hpow (by positivity) hu)
    (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

/-- One constant for the number of prices, allowances, times and slab choices. -/
def markBudget (k : ℕ) (A K₀ P : ℝ) : ℝ :=
  max 2 (max (190 * ((k : ℝ) + 1) * K₀ * A^2) (3 * P + 2))

lemma markBudget_one (k : ℕ) (A K₀ P : ℝ) : 1 ≤ markBudget k A K₀ P :=
  le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)

/-- L is the number of positive integer allowances. K₀ times R² counts
the possible redraws. The powers 3P and 2 pay for the three factors of
R and the two factors linear in the maximum allowance, respectively. -/
lemma charge_budget {k L ℓ : ℕ} {A K₀ P R h K b : ℝ} {B : ℝ≥0∞} {I : ℝ → ℝ}
    (hh : 1 ≤ h) (hA : 1 ≤ A) (hR : 0 ≤ R) (hRP : R ≤ h^P)
    (hL : (L : ℝ) ≤ 9 * A * h) (hK₀ : 1 ≤ K₀) (hI : 0 ≤ (ℓ : ℝ) * I b)
    (hB : B ≤ ENNReal.ofReal (K₀ * R^2 * Real.exp (1.2 * ℓ * I b)))
    (hK : markBudget k A K₀ P ≤ K) :
    (↑(k+1) : ℝ≥0∞) * B * ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) ≤
      ENNReal.ofReal (K * (1 + h)^K * Real.exp (K * ℓ * I b)) := by
  obtain ⟨h2,hpoly,hpow⟩ := (show 2 ≤ K ∧ 190 * ((k : ℝ) + 1) * K₀ * A^2 ≤ K ∧
      3 * P + 2 ≤ K by simpa only [markBudget,max_le_iff] using hK)
  have hh₀ := zero_lt_one.trans_le hh
  have hK' : 0 ≤ K := by linarith only [h2]
  have hAh := one_le_mul_of_one_le_of_one_le hA hh
  have h₁ : 2 * (L : ℝ) + 1 ≤ 19 * A * h := by linarith only [hAh,hL]
  have h₂ : 1 + (L : ℝ) ≤ 10 * A * h := by linarith only [hAh,hL]
  have h₃ : (h^P)^3 * h^2 ≤ (1 + h)^K := by
    calc
      _ = h^(3 * P + 2) := by
        rw [show 3 * P + 2 = ((P + P) + P) + (1 + 1) by ring,
          Real.rpow_add hh₀, Real.rpow_add hh₀, Real.rpow_add hh₀, Real.rpow_add hh₀,
          Real.rpow_one]
        ring
      _ ≤ h^K := Real.rpow_le_rpow_of_exponent_le hh hpow
      _ ≤ _ := Real.rpow_le_rpow hh₀.le (by linarith) hK'
  have h₄ : Real.exp (1.2 * ℓ * I b) ≤ Real.exp (K * ℓ * I b) := by
    rw [Real.exp_le_exp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) hI
  refine (mul_le_mul_left (mul_le_mul_right hB _) _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((k : ℝ) + 1) * (K₀ * (h^P)^2 * Real.exp (1.2 * ℓ * I b)) *
        ((19 * A * h) * h^P * (10 * A * h)) := by gcongr
    _ = (190 * ((k : ℝ) + 1) * K₀ * A^2) * ((h^P)^3 * h^2) *
        Real.exp (1.2 * ℓ * I b) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hpoly h₃ (by positivity) hK') h₄
      (Real.exp_nonneg _) (by positivity)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Absorb

end

section
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

/-- The upper bound for the centre offset allows rounding C R up.
The inverse success probability contributes exactly exp z. -/
lemma menu_coeff {m d : ℕ} {R C : ℝ} (z : ℝ) (hR : 1 ≤ R)
    (hm : (m : ℝ) ≤ R) (hd : (d : ℝ) ≤ C * R + 1) :
    (ENNReal.ofReal (Real.exp (-z)))⁻¹ *
        ((m : ℝ≥0∞) * ((2*d+1 : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((2 * C + 3) * R^2 * Real.exp z) := by
  have hd' : 2 * (d : ℝ) + 1 ≤ (2 * C + 3) * R := by linarith only [hd,hR]
  have hcost := mul_le_mul hm hd' (by positivity) (zero_le_one.trans hR)
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  refine (mul_le_mul_of_nonneg_left hcost (Real.exp_nonneg z)).trans ?_
  exact le_of_eq (by ring)

lemma menu_offset {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) :
    (⌈C * R⌉₊ : ℝ) ≤ C * R + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hR))).le

/-- On the final cuts the identity change costs one and fits the same budget. -/
lemma one_le_menu_budget {R C z : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hz : 0 ≤ z) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * C + 3) * R^2 * Real.exp z) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) (one_le_pow₀ hR)) (Real.one_le_exp hz))

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

/-- For each price and allowance the expected weight is measurable
up to a null set of observation times. -/
lemma mean_weight_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ) :
    AEMeasurable (fun r : ℝ => ∫⁻ ω, weight (N ω) t A B a h k r.toNNReal ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
  (weight_joint_ae hp hs hc t A B a h k).lintegral_prod_left'

/-- Apply E:sh-contacts-10 to each term of a countable mixture.
The coefficient k+1 stays outside the entire price sum until after
the exchange of the two countable sums. -/
lemma accumulate_eq (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (k : ℕ) (q : ℕ → ℝ≥0∞) (h : ℕ → ℝ) :
    (↑(k+1) : ℝ≥0∞) * (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∑' j : ℕ,
      q j * ∫⁻ ω, weight (N ω) t A B a (h j) k r.toNNReal ∂P) =
      ∑' j, q j * moment P N t A B (k+1) (h j) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let f := fun (a : ℤ) (j : ℕ) (r : ℝ) =>
    ∫⁻ ω, weight (N ω) t A B a (h j) k r.toNNReal ∂P
  have hm (a : ℤ) (j : ℕ) : AEMeasurable (f a j) μ :=
    mean_weight_ae hp hs hc t A B a (h j) k
  have inner (a : ℤ) : (∫⁻ r, ∑' j, q j * f a j r ∂μ) =
      ∑' j, q j * ∫⁻ r, f a j r ∂μ := by
    rw [lintegral_tsum fun j => (hm a j).const_mul (q j)]
    exact tsum_congr fun j => lintegral_const_mul'' _ (hm a j)
  change (↑(k+1) : ℝ≥0∞) * (∑' a, ∫⁻ r, ∑' j, q j * f a j r ∂μ) = _
  rw [tsum_congr inner, tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left, moment_succ hp hs hc]
  exact mul_left_comm _ _ _

/-- A per-price and per-cut upper bound suffices. All interchanges use
only the expected weights on the right. No measurability of F is needed. -/
lemma accumulate_bad (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (k : ℕ) {K D c η x : ℝ} (hK : 0 ≤ K)
    (F : ℤ → Time → Ω → ℝ≥0∞)
    (hF : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, F a s ω ∂P) ≤ ∑' j : ℕ, (if x ≤ D * 2^j then
        ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
          (∫⁻ ω, weight (N ω) t A B a (D * 2^j) k s ∂P) else 0)) :
    (↑(k+1) : ℝ≥0∞) * (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, F a r.toNNReal ω ∂P) ≤
      Cell.FixedCount.tail (moment P N t A B (k+1)) K D c η x := by
  let q := fun j : ℕ => if x ≤ D * 2^j then
    ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) else 0
  refine le_trans ?_ ((accumulate_eq hp hs hc t A B k q (fun j => D * 2^j)).trans ?_).le
  · refine mul_le_mul_right (tsum_le_tsum fun a => ?_) _
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h := hF a r.toNNReal (Real.toNNReal_pos.mpr hr.1)
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    simpa only [q, ite_mul, zero_mul] using h
  · rw [Cell.FixedCount.tail, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [q]
    split
    · rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
        ENNReal.ofReal_mul hK, mul_assoc]
    · rw [zero_mul, mul_zero]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

/-- The successful charge is measurable after taking its expectation. -/
lemma mean_charge_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (U V : Sources) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ) :
    AEMeasurable (fun r : ℝ => ∫⁻ ω, charge (N ω) t U V a L R k X r ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := by
  obtain ⟨g,mg,hg⟩ := charge_reader hp hs t U V a L R k X
    (fun i => markedCuts_reader hp hs t U V a i R)
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  have hm : AEMeasurable (fun z : Ω × ℝ => charge (N z.1) t U V a L R k X z.2)
      (P.prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))) := by
    refine (mg.comp m).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2] with z hn
    exact hg _ hn z.2
  exact hm.lintegral_prod_left'

/-- The factor k+1 remains on successful replacements. For each dyadic
failure it is absorbed by the ordered moment identity at the new allowance. -/
lemma accumulate_step (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) {U V : Sources} (hU : U ≠ []) (hV : V ≠ [])
    (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ) (B : ℝ≥0∞) {K D c η x : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, weight (N ω) t U V a x k s ∂P) ≤
        B * (∫⁻ ω, charge (N ω) t U V a L R k X s ∂P) +
        ∑' j : ℕ, (if x ≤ D * 2^j then
          ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
            (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)) :
    moment P N t U V (k+1) x ≤
      (↑(k+1) : ℝ≥0∞) * B * ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) *
        moment P N t U V k X +
      Cell.FixedCount.tail (moment P N t U V (k+1)) K D c η x := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let G := fun (a : ℤ) (r : ℝ) => ∫⁻ ω, charge (N ω) t U V a L R k X r ∂P
  let F := fun (a : ℤ) (s : Time) => ∑' j : ℕ, (if x ≤ D * 2^j then
    ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
      (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)
  have hm (a : ℤ) : AEMeasurable (G a) μ := mean_charge_ae hp hs hc t U V a L R k X
  have bound (a : ℤ) : (∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
      ∫⁻ ω, weight (N ω) t U V a x k r.toNNReal ∂P) ≤
        B * (∫⁻ r, G a r ∂μ) + ∫⁻ r, F a r.toNNReal ∂μ := by
    rw [← lintegral_const_mul'' B (hm a), ← lintegral_add_left' ((hm a).const_mul B)]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have he := hstep a r.toNNReal (Real.toNNReal_pos.mpr hr.1)
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [Real.coe_toNNReal r hr.1.le] at he
    exact he
  have hbad := accumulate_bad hp hs hc t U V k (D := D) (c := c) (η := η) (x := x)
    hK (fun a s _ => F a s) (by
      intro a s _ _
      change (∫⁻ _ : Ω, F a s ∂P) ≤ F a s
      simp)
  simp only [lintegral_const, measure_univ, mul_one] at hbad
  rw [moment_succ hp hs hc]
  refine (mul_le_mul_right (tsum_le_tsum bound) _).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, mul_add]
  refine add_le_add ?_ hbad
  have hgood := charge_bound hp hs hc hU hV t L R k X
    (fun a i => markedCuts_reader hp hs t U V a i R)
  rw [mul_assoc (↑(k+1) : ℝ≥0∞) B, mul_assoc (↑(k+1) : ℝ≥0∞) (B * _), mul_assoc B]
  exact mul_le_mul_right (mul_le_mul_right hgood B) _

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {I : ℝ → ℝ} {ρ lam A C x b : ℝ} {w ℓ : ℕ}

/-- The rounded allowance covers the final ages and still costs at most
9Ax. Both conclusions include the possibility of an integral 4bℓ. -/
lemma rounded_mark (hl : Cell.Slab.Lengths I ρ lam A C x b w ℓ)
    (hx : 1 ≤ x) (hA : 1 ≤ A) :
    x ≤ (⌈4 * b * ℓ⌉₊ : ℝ) ∧ (⌈4 * b * ℓ⌉₊ : ℝ) ≤ 9 * A * x := by
  obtain ⟨hb,_,_,_,_,_,hlo,hhi,_⟩ := hl
  have hx₀ := zero_le_one.trans hx
  have hAx := le_mul_of_one_le_left hx₀ hA
  have hround := Nat.ceil_lt_add_one (show 0 ≤ 4 * b * ℓ by positivity)
  constructor
  · exact le_trans (by linarith only [hx₀,hAx,hlo]) (Nat.le_ceil (4 * b * ℓ))
  · linarith only [hround,hx,hAx,hhi]

namespace Absorb

/-- E bounds the new tolerance in units of the slab length. -/
def stepBudget (k : ℕ) (A K₀ p E C : ℝ) : ℝ :=
  enlarged (max (markBudget k A K₀ p) E) C A

lemma stepBudget_one (k : ℕ) (A K₀ p E C : ℝ) : 1 ≤ stepBudget k A K₀ p E C :=
  enlarged_one ((markBudget_one k A K₀ p).trans (le_max_left _ E)) C A

end Absorb

/-- A per-cut estimate with a single successful charge and a dyadic
error implies the step used in the induction over all samples. -/
lemma scaled_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) {U V : Sources} (hU : U ≠ []) (hV : V ≠ [])
    {k L : ℕ} {R X K K₀ p E D c om J : ℝ} {B : ℝ≥0∞}
    (hl : Cell.Slab.Lengths I ρ lam A C x b w ℓ) (hx : 1 ≤ x) (hA : 1 ≤ A)
    (hR : 0 ≤ R) (hRp : R ≤ x^p) (hL : (L : ℝ) ≤ 9 * A * x)
    (hX : X ≤ E * ℓ) (hK₀ : 1 ≤ K₀)
    (hB : B ≤ ENNReal.ofReal (K₀ * R^2 * Real.exp (1.2 * ℓ * I b)))
    (hJ : 0 ≤ J) (hK : Absorb.stepBudget k A K₀ p E C ≤ K)
    (hstep : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, weight (N ω) t U V a x k s ∂P) ≤
        B * (∫⁻ ω, charge (N ω) t U V a L R k X s ∂P) +
        ∑' j : ℕ, (if x ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c * ((2 : ℝ)^j)^(1 - om))) *
            (∫⁻ ω, weight (N ω) t U V a (D * 2^j) k s ∂P) else 0)) :
    moment P N t U V (k+1) x ≤
      ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
        moment P N t U V k (K * x ^ (1 + ρ)) +
      Cell.FixedCount.tail (moment P N t U V (k+1)) J D c (1 - om) x := by
  let Z := max (Absorb.markBudget k A K₀ p) E
  have hz : Absorb.markBudget k A K₀ p ≤ Z := le_max_left _ _
  have hz₁ := (Absorb.markBudget_one k A K₀ p).trans hz
  have hI : 0 ≤ (ℓ : ℝ) * I b :=
    le_trans (Real.rpow_nonneg (zero_le_one.trans hx) (1/2 : ℝ)) hl.2.2.2.2.2.2.2.2.1
  have hcost := Absorb.charge_budget hx hA hR hRp hL hK₀ hI hB hz
  have hm := moment_mono P N t U V k
  have hX' : X ≤ Z * ℓ :=
    hX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine (accumulate_step hp hs hc t hU hV L R k X B hJ hstep).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (Absorb.rescale hm hl hx hz₁ hK)
  exact (mul_le_mul_left hcost _).trans (mul_le_mul_right (hm hX') _)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
