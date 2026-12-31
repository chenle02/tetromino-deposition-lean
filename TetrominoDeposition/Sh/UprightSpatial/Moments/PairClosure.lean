/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/PairClosure.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.PriceCompare
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.PriceDuration
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.ShortBound
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.Recovery
public import TetrominoDeposition.Cell.PairedContactsAbsorb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical PairBound
universe u

/-- The duration and the mass of near sites at contact. The cost of
the short interval and that of the successful charges have smaller
exponents than the one in the failure tail. -/
theorem pairFromCount : PairFromCount.{u} := by
  intro ins hb p
  obtain ⟨lp,C,hp0,_,_,price⟩ := price_duration ins p
  obtain ⟨le',E,he0,he1,hE,short⟩ := short_bound ins hb p
  obtain ⟨η,hη,hη1,late⟩ := recovery ins
  let lam := min η (min lp le') / 2
  have hm : 0 < min η (min lp le') := by positivity
  have h0 : 0 < lam := half_pos hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show lam < min η (min lp le') from half_lt_self hm)
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  let ω := lam / 10
  obtain ⟨P,A,J,D,c,H,hP,ha,hJ,hD,hc,hh,step⟩ :=
    late ω (by positivity) (by unfold ω; linarith)
  obtain ⟨E',_,ecost⟩ := early_cost P (zero_le_one.trans hP) hE (sub_pos.mpr he1)
  have hB : 1 ≤ (10:ℝ)^8 := by norm_num
  obtain ⟨L,hL,cost⟩ := Cell.PairedBound.costs (E := E') (C := C) ha hB
    (show 1-η ≤ 1-lam by linarith) (show 1-lp ≤ 1-lam by linarith)
    (show 1-le' ≤ 1-lam by linarith)
  obtain ⟨K,hK,absorb⟩ := Cell.PairedBound.absorb (A := J) (D := D)
    (zero_lt_one.trans_le hJ) (zero_lt_one.trans_le hD) hc (show 0 < 1-lam by linarith)
    (show 1-lam < 1-ω by unfold ω; linarith) hL hh
  refine ⟨lam,K,h0,h₁.trans hη1,zero_lt_one.trans_le hK,?_⟩
  intro Ω _ μ _ N h t ht n hn
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by exact one_le_two.trans ht)
  have hT := zero_le_one.trans (scale_one ins h t n p)
  have hearly (x : ℝ) (hx : 1 ≤ x) :=
    (early_le h t n p x (x^P) _ (short Ω μ N h t ht n hn x hx)).trans (ecost x _ hx hT)
  suffices hbound : ∀ x : ℝ, 1 ≤ x → positions μ N t n p x ≤
      ENNReal.ofReal (K * scale μ N t n p * Real.exp (K * x^(1-lam))) from
    fun x hx => ⟨duration_le_positions h t n p hx, hbound x hx⟩
  refine absorb _ _ _ hT ht1 (positions_mono h t n p) ?_ ?_
  · intro x hx
    have hx1 := ht1.trans hx
    have hpow : x ≤ x^P := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 hP
    rw [all_early μ N t n p x (hx.trans hpow)]
    exact (hearly x hx1).trans ((le_add_of_nonneg_right bot_le).trans (cost x hx1 _ hT))
  · intro x hx
    have hx1 := hh.trans hx
    have hbx := one_le_mul_of_one_le_of_one_le hB hx1
    have recu := step Ω μ N h t n hn p x hx
    rw [← add_assoc] at recu
    exact recu.trans (add_le_add ((add_le_add (hearly x hx1)
      (mul_le_mul_right (price Ω μ N h t ht n hn _ hbx) _)).trans
        (cost x hx1 _ hT)) le_rfl)

end TetrominoDeposition.Sh.UprightSpatial.Moments
