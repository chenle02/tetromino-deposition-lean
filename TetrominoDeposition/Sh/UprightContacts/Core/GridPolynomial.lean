/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ GridPolynomial,
GridPowers, GridRates, GridUnion.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import TetrominoDeposition.Sh.UprightContacts.Core.SuccessRates
public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Sh.UprightContacts.Core.GreedyLocal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

variable {p c K x m ℓ y R : ℝ}

lemma ceil_bounds (hp : 0 ≤ p) (hx : 1 ≤ x) :
    x^p ≤ (⌈x^p⌉₊ : ℝ) ∧ (⌈x^p⌉₊ : ℝ) ≤ 2 * x^p := by
  have h := Real.one_le_rpow hx hp
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

lemma radius (hp : 0 ≤ p) (hx : 4 ≤ x) (hl : ℓ ≤ x^3)
    (hm : m ≤ 2 * x^p) (hm₀ : 0 ≤ m) :
    x + m*ℓ ≤ x^(p+4) := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hpow : x ≤ x^(p+3) := Real.self_le_rpow_of_one_le hx₁ (by linarith only [hp])
  have hml : m*ℓ ≤ 2 * x^(p+3) := by
    calc
      _ ≤ m * x^3 := mul_le_mul_of_nonneg_left hl hm₀
      _ ≤ 2 * x^p * x^3 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [Real.rpow_add hx₀, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, mul_assoc]
  calc
    _ ≤ x^(p+3) * 3 := by linarith only [hpow,hml]
    _ ≤ x^(p+3) * x := mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = _ := by rw [← Real.rpow_add_one hx₀.ne', show p+3+1 = p+4 by ring]

/-- A single argument xy controls the radius and the extra denominator m+1. -/
lemma price (hp : 0 ≤ p) (hx : 4 ≤ x) (hy : 1 ≤ y) (hK : 1 ≤ K)
    (hk : K ≤ x) (hm : m ≤ R) (hxR : x ≤ R) (hR : R ≤ x^(p+4)) :
    K * (1 + R*y)^K * (m+1) ≤ (x*y)^((p+5)*(K+2)) := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hu := one_le_mul_of_one_le_of_one_le hx₁ hy
  have hu₀ := zero_lt_one.trans_le hu
  have hry := le_mul_of_one_le_right (zero_le_one.trans (hx₁.trans hxR)) hy
  have hbase : 1 ≤ 1 + R*y := by linarith only [hry,hxR,hx]
  have hp₁ : 1 ≤ p+4 := by linarith only [hp]
  have hpow : R*y ≤ (x*y)^(p+4) := by
    rw [Real.mul_rpow (zero_le_one.trans hx₁) (zero_le_one.trans hy)]
    exact mul_le_mul hR (Real.self_le_rpow_of_one_le hy hp₁) (zero_le_one.trans hy)
      (by positivity)
  have hdom : 1 + R*y ≤ (x*y)^(p+5) := by
    have ht : 2 ≤ x*y := by
      linarith only [hx,le_mul_of_one_le_right (zero_le_one.trans hx₁) hy]
    rw [show p+5 = (p+4)+1 by ring, Real.rpow_add_one hu₀.ne']
    have hs := Real.one_le_rpow hu (zero_le_one.trans hp₁)
    exact le_trans (by linarith only [hpow,hs] : 1 + R*y ≤ (x*y)^(p+4) * 2)
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hk' : K ≤ 1 + R*y := by linarith only [hk,hxR,hry]
  have hm' : m+1 ≤ 1 + R*y := by linarith only [hm,hry]
  have hb₀ := zero_lt_one.trans_le hbase
  calc
    _ ≤ K * (1 + R*y)^K * (1 + R*y) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ ≤ (1 + R*y) * (1 + R*y)^K * (1 + R*y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by positivity)) hb₀.le
    _ = (1 + R*y)^(K+2) := by rw [Real.rpow_add hb₀,Real.rpow_two]; ring
    _ ≤ ((x*y)^(p+5))^(K+2) := by
      exact Real.rpow_le_rpow hb₀.le hdom (by linarith only [hK])
    _ = _ := by rw [← Real.rpow_mul hu₀.le]

/-- Explicit threshold for absorbing a power into half of the exponent. -/
lemma poly {u e : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hu : 1 ≤ u)
    (hlarge : (16 * e / c)^8 ≤ u) :
    u^e ≤ Real.exp (c/2 * u^(1/4 : ℝ)) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hbase : 0 ≤ 16 * e / c := by positivity
  have hr := Real.rpow_le_rpow (pow_nonneg hbase 8) hlarge
    (show (0 : ℝ) ≤ 1/8 by norm_num)
  rw [← Real.rpow_natCast_mul hbase, show ((8:ℕ):ℝ) * (1/8) = 1 by norm_num,
    Real.rpow_one, div_le_iff₀ hc] at hr
  have hscale : 8 * e ≤ c / 2 * u^(1/8 : ℝ) := by linarith only [hr]
  rw [Real.rpow_def_of_pos hu₀, Real.exp_le_exp]
  calc
    Real.log u * e ≤ u^(1/8 : ℝ) / (1/8) * e :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hu₀.le (by norm_num)) he
    _ = 8 * e * u^(1/8 : ℝ) := by ring
    _ ≤ c / 2 * u^(1/8 : ℝ) * u^(1/8 : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hu₀, show (1/8:ℝ)+1/8=1/4 by norm_num]

end TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

end

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

variable {p om c L x m ℓ y : ℝ}

/-- The same power of m pays for the slab length and the fixed multiplicity
in both ranges. The factor x^(1/4) is still available for polynomial losses. -/
lemma reserve (ho : 0 < om) (hp : 16 / om < p) (hc : 0 < c) (hL : 1 ≤ L)
    (hx : 1 ≤ x) (hbig : 2 * L / c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3) (hm : x^p ≤ m) :
    L * ℓ^(1-om) ≤ c/2 * m^(3*om/4) := by
  have hx₀ := zero_le_one.trans hx
  have he : ((4 : ℕ) : ℝ) ≤ p * (3*om/4) := by
    push_cast
    linarith only [(div_lt_iff₀ ho).mp hp]
  have hat : x^4 ≤ m^(3*om/4) := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hx₀ _) hm (by positivity))
    rw [← Real.rpow_mul hx₀]
    exact (Real.rpow_natCast x 4).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx he)
  have hL' : L ≤ c/2 * x := by linarith only [(div_le_iff₀ hc).mp hbig]
  have hl' : ℓ^(1-om) ≤ x^3 :=
    (Real.rpow_le_self_of_one_le (hx.trans hl) (sub_le_self _ ho.le)).trans hu
  calc
    _ ≤ L * x^3 := mul_le_mul_of_nonneg_left hl' (zero_le_one.trans hL)
    _ ≤ c/2 * x * x^3 := mul_le_mul_of_nonneg_right hL' (by positivity)
    _ = c/2 * x^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hat (by positivity)

/-- Below m the required exponent is linear in the dyadic scale y. -/
lemma below (ho : 0 < om) (hc : 0 < c) (hm : 1 ≤ m) (hy : 1 ≤ y)
    (hl : 1 ≤ ℓ) (hs : L * ℓ^(1-om) ≤ c/2 * m^(3*om/4)) (hym : y ≤ m) :
    (m*ℓ)^(1-om) * (L*y/m) ≤ c/2 * y^(1-om/4) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hy₀ := zero_lt_one.trans_le hy
  have hl₀ := zero_lt_one.trans_le hl
  have hpow := Real.rpow_le_rpow hy₀.le hym (show 0 ≤ om/4 by positivity)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm₀ om)
  calc
    _ = L * ℓ^(1-om) * (y^(1-om/4) * y^(om/4)) := by
      rw [Real.mul_rpow hm₀.le hl₀.le, ← Real.rpow_add hy₀, sub_add_cancel, Real.rpow_one]
      calc
        _ = (m^(1-om) * m^om / m) * (L * ℓ^(1-om) * y) := by
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [← Real.rpow_add hm₀, sub_add_cancel, Real.rpow_one,
          div_self hm₀.ne', one_mul]
    _ ≤ c/2 * m^(3*om/4) * (y^(1-om/4) * m^(om/4)) :=
      mul_le_mul hs (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
        (by positivity)
    _ = c/2 * y^(1-om/4) * (m^(3*om/4) * m^(om/4)) := by ring
    _ = _ := by rw [← Real.rpow_add hm₀, show 3*om/4+om/4 = om by ring]

/-- At or above m the additional power is supplied by y itself. -/
lemma above (ho : 0 < om) (hc : 0 < c) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hy : 1 ≤ y) (hl : 1 ≤ ℓ)
    (hs : L * ℓ^(1-om) ≤ c/2 * m^(3*om/4)) (hmy : m ≤ y) :
    (y*ℓ)^(1-om) ≤ c/2 * y^(1-om/4) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hl₀ := zero_lt_one.trans_le hl
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hm) hmy
    (show 0 ≤ 3*om/4 by positivity)
  have H : ℓ^(1-om) ≤ c/2 * y^(3*om/4) :=
    ((le_mul_of_one_le_left (by positivity) hL).trans hs).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hy₀ (3*om/4))
  calc
    _ = ℓ^(1-om) * y^(1-om/4) := by
      rw [Real.mul_rpow hy₀.le hl₀.le, mul_comm (y^(1-om)), mul_assoc, ← Real.rpow_add hy₀,
        show 1-om+3*om/4 = 1-om/4 by ring]
    _ ≤ c/2 * y^(3*om/4) * y^(1-om/4) := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

end

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

variable {p om c K L x m ℓ y : ℝ}

def cutoff (p K L c : ℝ) : ℝ :=
  max 4 (max K (max (2*L/c) ((16*((p+5)*(K+2))/c)^8)))

lemma cutoff_one (p K L c : ℝ) : 1 ≤ cutoff p K L c :=
  (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)

lemma pay_prefactor (ho' : om < 1/4) (hp : 0 ≤ p) (hc : 0 < c) (hK : 1 ≤ K)
    (hx : cutoff p K L c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3)
    (hm : x^p ≤ m) (hm' : m ≤ 2*x^p) (hy : 1 ≤ y) :
    K * (1 + (x+m*ℓ)*y)^K * Real.exp (-(c*x^(1/4:ℝ)*y^(1-om/4))) * (m+1)
      ≤ Real.exp (-(c/2*y^(1-om/4))) := by
  have hx₁ := (cutoff_one p K L c).trans hx
  simp only [cutoff, max_le_iff] at hx
  obtain ⟨hx₄, hkx, _, hbig⟩ := hx
  have hℓ₁ := hx₁.trans hl
  have hm₁ := (Real.one_le_rpow hx₁ hp).trans hm
  have hx₀ := zero_le_one.trans hx₁
  have hm₀ := zero_le_one.trans hm₁
  have hmR : m ≤ x+m*ℓ :=
    (le_mul_of_one_le_right hm₀ hℓ₁).trans (le_add_of_nonneg_left hx₀)
  have hxR : x ≤ x+m*ℓ := le_add_of_nonneg_right (mul_nonneg hm₀ (zero_le_one.trans hℓ₁))
  have a := price hp hx₄ hy hK hkx hmR hxR (radius hp hx₄ hu hm' hm₀)
  have b := poly (e := (p+5)*(K+2)) hc (by positivity)
    (one_le_mul_of_one_le_of_one_le hx₁ hy) (hbig.trans (le_mul_of_one_le_right hx₀ hy))
  have hv : c/2 * (x*y)^(1/4:ℝ) ≤ c/2 * x^(1/4:ℝ) * y^(1-om/4) := by
    rw [Real.mul_rpow hx₀ (zero_le_one.trans hy), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith only [ho'])) (by positivity)
  have hr : c/2 * y^(1-om/4) ≤ c/2 * x^(1/4:ℝ) * y^(1-om/4) :=
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx₁ (by norm_num)))
      (by positivity)
  rw [mul_right_comm (K * _) _ (m+1)]
  refine (mul_le_mul_of_nonneg_right (a.trans b) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hv, hr])

lemma at_cutoff (hL : 1 ≤ L) (ho : 0 < om) (ho' : om < 1/4) (hp : 16 / om < p)
    (hc : 0 < c) (hK : 1 ≤ K) (hx : cutoff p K L c ≤ x) (hl : x ≤ ℓ) (hu : ℓ ≤ x^3)
    (hm : x^p ≤ m) (hm' : m ≤ 2*x^p) (hy : 1 ≤ y) :
    let R := x + m*ℓ
    let q := K * (1+R*y)^K * Real.exp (-(c*x^(1/4:ℝ)*y^(1-om/4)))
    (y ≤ m → q ≤ Real.exp (-((m*ℓ)^(1-om)*(L*y/m))) / (m+1)) ∧
    (m ≤ y → q ≤ Real.exp (-((y*ℓ)^(1-om)))) := by
  intro R q
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hx₁ := (cutoff_one p K L c).trans hx
  have hm₁ := (Real.one_le_rpow hx₁ hp₀).trans hm
  have hbig : 2*L/c ≤ x := by
    simp only [cutoff, max_le_iff] at hx
    exact hx.2.2.1
  have hs := reserve ho hp hc hL hx₁ hbig hl hu hm
  have ht : q * (m+1) ≤ Real.exp (-(c/2*y^(1-om/4))) :=
    pay_prefactor ho' hp₀ hc hK hx hl hu hm hm' hy
  constructor
  · intro hym
    rw [le_div_iff₀ (by linarith only [hm₁])]
    exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg (below ho hc hm₁ hy (hx₁.trans hl) hs hym)))
  · intro hmy
    have hℓ := hx₁.trans hl
    have hq : 0 ≤ q := by
      dsimp only [q, R]
      positivity
    refine (le_mul_of_one_le_right hq (show 1 ≤ m+1 by linarith only [hm₁])).trans
      (ht.trans ?_)
    exact Real.exp_le_exp.mpr (neg_le_neg (above ho hc hL hm₁ hy hℓ hs hmy))

end TetrominoDeposition.Sh.Upright.IntegerContacts.GridRates

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box)
open BarTest (band)

variable {s₀ ℓ : Time} {L m q j : ℕ}

/-- At a possibly saturated bottom the subtraction still describes the window. -/
lemma blockEnd_add (s₀ ℓ : Time) (q r : ℕ) :
    blockEnd s₀ ℓ (q+r) = blockEnd s₀ ℓ q - (r:Time)*ℓ := by
  rw [blockEnd, blockEnd, Nat.cast_add, add_mul, tsub_tsub]

lemma blockEnd_top (hs : (m:Time)*ℓ ≤ s₀) (hq : q < m) :
    blockEnd s₀ ℓ (q+1) + ℓ = blockEnd s₀ ℓ q := by
  rw [blockEnd_add, Nat.cast_one, one_mul, blockEnd]
  refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hs))
  have hq' : (q:Time) + 1 ≤ (m:Time) := by exact_mod_cast (show q+1 ≤ m from hq)
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hq' (bot_le : 0 ≤ ℓ)

namespace GridTests

variable {K R h c om y l : ℝ} {i : ℤ} {F : ℤ → Set ClockField}

def bag (i : ℤ) (R : ℝ) (F : ℤ → Set ClockField) : Set ClockField :=
  ⋃ e : ℤ, if |(e:ℝ) - i| ≤ 300*R then F e else ∅

lemma mem_bag {X : ClockField} {e : ℤ} (he : |(e:ℝ) - i| ≤ 300*R) (hx : X ∈ F e) :
    X ∈ bag i R F :=
  mem_iUnion.mpr ⟨e, by rwa [ite_eq_left he]⟩

lemma bag_local (hK : 1 ≤ K) (hL : K+300 ≤ (L:ℝ)) (hs : (m:Time)*ℓ ≤ s₀) (hq : q < m)
    (hf : ∀ e, IsLocal (box (blockEnd s₀ ℓ (q+1)+ℓ)
      (K * ((2:ℝ)^j*ℓ)).toNNReal e (K * ((2:ℝ)^j*ℓ))) (F e)) :
    IsLocal (strip (band i ((L:ℝ) * max R ((2:ℝ)^j*ℓ)))
      (blockEnd s₀ ℓ (q + L*2^j)) (blockEnd s₀ ℓ q)) (bag i R F) := by
  apply IsLocal.iUnion
  intro e
  split
  · rename_i he
    have hl : (K * ((2:ℝ)^j*ℓ)).toNNReal ≤ ((L*2^j:ℕ):Time)*ℓ := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
    have hr : |(e:ℝ) - i| + K * ((2:ℝ)^j*ℓ) ≤ (L:ℝ) * max R ((2:ℝ)^j*ℓ) := by
      have ht := le_max_right R ((2:ℝ)^j*ℓ)
      have hn := le_trans (by positivity : 0 ≤ (2:ℝ)^j*ℓ) ht
      calc
        _ ≤ 300 * max R ((2:ℝ)^j*ℓ) + K * max R ((2:ℝ)^j*ℓ) :=
          add_le_add (he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
            (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hK))
        _ ≤ _ := by
          rw [← add_mul, add_comm (300:ℝ)]
          exact mul_le_mul_of_nonneg_right hL hn
    have hg := hf e
    rw [blockEnd_top hs hq] at hg
    rw [blockEnd_add]
    exact hg.mono (Cell.SpatialTest.box_mono hl hr)
  · exact Cell.SpatialTest.isLocal_empty _

lemma bag_price (hK : 1 ≤ K) (hR : 1 ≤ R) (hl : 0 ≤ l) (hlR : l ≤ R) (hy : 1 ≤ y) :
    (2 * (300*R) + 1) * price K c h om (y*l) y ≤ price (700*K) c h om (R*y) y := by
  have hry := le_mul_of_one_le_right (zero_le_one.trans hR) hy
  have hbase : 1 ≤ 1 + R*y := by linarith only [hR,hry]
  have hb := zero_lt_one.trans_le hbase
  have hdom : (1 + y*l)^K ≤ (1 + R*y)^K := by
    have hmul := mul_le_mul_of_nonneg_right hlR (zero_le_one.trans hy)
    rw [mul_comm l] at hmul
    exact Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hmul) (zero_le_one.trans hK)
  unfold price
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ (700*(1+R*y)) * (K*(1+R*y)^K) :=
      mul_le_mul (by linarith only [hR,hry])
        (mul_le_mul_of_nonneg_left hdom (zero_le_one.trans hK)) (by positivity) (by positivity)
    _ = 700*K*(1+R*y)^(K+1) := by rw [Real.rpow_add_one hb.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hK])) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma bag_bound (i : ℤ) (hK : 1 ≤ K) (hR : 1 ≤ R) (hl : 0 ≤ l) (hlR : l ≤ R)
    (hy : 1 ≤ y)
    (hf : ∀ e, P {x | fieldOf (N x) full ∈ F e} ≤ ENNReal.ofReal (price K c h om (y*l) y)) :
    P {x | fieldOf (N x) full ∈ bag i R F} ≤ ENNReal.ofReal (price (700*K) c h om (R*y) y) := by
  let W := fun e : ℤ =>
    {x | fieldOf (N x) full ∈ (if |(e:ℝ) - i| ≤ 300*R then F e else ∅)}
  have hu : {x | fieldOf (N x) full ∈ bag i R F} = ⋃ e, W e := by
    ext x
    simp only [bag,W,mem_ofPred_eq,mem_iUnion]
  rw [hu]
  apply (measure_iUnion_le W).trans
  refine le_trans (price_sum_le (i:ℝ) (h := 300*R) (by positivity) _
    (ENNReal.ofReal (price K c h om (y*l) y)) ?_ ?_) ?_
  · intro e he
    by_contra he'
    exact he (by simp [W, he'])
  · intro e
    by_cases he : |(e:ℝ) - i| ≤ 300*R
    · simpa only [W, ite_eq_left he] using hf e
    · simp [W, he]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (bag_price hK hR hl hlR hy)

end GridTests

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
