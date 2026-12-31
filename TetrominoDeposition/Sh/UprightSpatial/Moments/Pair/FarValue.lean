/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/FarValue.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Peak
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteMove

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
open IntegerContacts (continuation SamePrefix)

variable {x y : Counts} {t s R : Time} {a i k j : ℤ} {n d : ℕ} {h A g : ℝ}

/-- A strict gain beyond the deficit at i beats the old optimum,
regardless of which colour reached i. -/
lemma strict_gain (hy : good y) (hst : s ≤ t) (e : SamePrefix x y s t)
    (hi : Gains.atSite x t s n a h i) (hg : continuation x s i + h < continuation y s i) :
    optimum x t n a < optimum y t n a := by
  have hδ : continuation x s i + (h + (continuation y s i - (continuation x s i + h))) ≤
      continuation y s i := by apply le_of_eq; ring
  let δ := continuation y s i - (continuation x s i + h)
  have step : total x t s n a i + ((h+δ : ℝ) : WithBot ℝ) ≤ total y t s n a i := by
    unfold total arrival
    rw [e.priced_eq,add_assoc,← WithBot.coe_add]
    exact add_le_add_right (WithBot.coe_le_coe.mpr hδ) _
  have hl := (add_le_add_left hi.2 ((h+δ : ℝ) : WithBot ℝ)).trans
    (step.trans ((Gains.peak hy hst n a).2 ⟨i,rfl⟩))
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hl
  unfold δ at hl
  linarith only [hl,hg]

lemma far_value (hx : good x) (hy : good y) (hst : s ≤ t) (e : SamePrefix x y s t)
    (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (ha : h + g ≤ A) (hup : ∀ z, continuation y s z ≤ continuation x s z + g)
    (he : ∀ z : ℤ, 700*(R:ℝ) < |(i:ℝ)-z| → continuation y s z = continuation x s z)
    (hg : continuation x s i + h < continuation y s i)
    (hi : Gains.atSite x t s n a h i) (hfar : (d:ℤ) < |i-k|)
    (hop : IntegerContacts.opposite (arrival x t s n a k) (arrival x t s n a (k+1)))
    (hboth : ∀ l, total x t s n a l ≤ total x t s n a k + (h : WithBot ℝ) ∧
      total x t s n a l ≤ total x t s n a (k+1) + (h : WithBot ℝ))
    (hwin : total y t s n a j = ↑(optimum y t n a)) :
    contact y t s n a A ∧ |i-j| ≤ (d:ℤ) := by
  have same (z : ℤ) (hz : (⌈700*(R:ℝ)⌉₊:ℤ) < |i-z|) :
      total y t s n a z = total x t s n a z := by
    have hd' : 700*(R:ℝ) < |(i:ℝ)-z| :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hz)
    have hc : BarTest.free y s z = BarTest.free x s z := he z hd'
    unfold total arrival
    rw [e.priced_eq,hc]
  constructor
  · unfold arrival at hop
    rw [e.priced_eq] at hop
    refine ⟨k,hop,?_⟩
    intro l
    have up : total y t s n a l ≤ total x t s n a l + (g : WithBot ℝ) :=
      e.symm.total_le hup [(0,0)] [(n,(a:ℝ)/4)] 0 l
    have comp (z : ℤ) (hz : (⌈700*(R:ℝ)⌉₊:ℤ) < |i-z|)
        (h₀ : total x t s n a l ≤ total x t s n a z + (h : WithBot ℝ)) :
        total y t s n a l ≤ total y t s n a z + (A : WithBot ℝ) := by
      rw [same z hz]
      refine up.trans ((add_le_add_left h₀ _).trans ?_)
      rw [add_assoc,← WithBot.coe_add]
      exact add_le_add_right (WithBot.coe_le_coe.mpr ha) _
    have htri := abs_sub_le i (k+1) k
    rw [add_sub_cancel_left,abs_one] at htri
    exact ⟨comp k (by omega) (hboth l).1,comp (k+1) (by omega) (hboth l).2⟩
  · by_contra hne
    rw [same j (by omega)] at hwin
    have hh : (optimum y t n a : WithBot ℝ) ≤ ↑(optimum x t n a) :=
      (Gains.peak hx hst n a).2 ⟨j,hwin⟩
    exact (strict_gain hy hst e hi hg).not_ge (WithBot.coe_le_coe.mp hh)

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
