/-
Le Chen. T:sh-order. The estimate for one order j follows from the same estimate
at j−1, with the local failure term at j retained. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Family
public import TetrominoDeposition.Sh.Contacts.ScreenMenu
public import TetrominoDeposition.Sh.Contacts.OnFull
public import TetrominoDeposition.Sh.AnchorRedrawTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

universe u

attribute [local instance] Sample.space Sample.prob

set_option maxHeartbeats 700000 in
lemma iterate (hp : PathMaxima) (hs : ScoreMaxima) (hcut : CutLaw)
    (hred : AnchorRedraw.{u}) (h6 : AnchorTests.{u}) (h5 : AnchorSecants.{u})
    (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ om : ℝ, 0 < om → om < lam/4 →
    ∃ K J D c H : ℝ, 1 ≤ K ∧ 0 < J ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
    ∀ (X : Sample.{u}) (x : ℝ), H ≤ x →
      X.M (k+1) x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
        X.M k (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (X.M (k+1)) J D c (1 - om) x := by
  obtain ⟨v,hv,hon⟩ := physical_speed h5
  obtain ⟨hsp,hseg,⟨I,hI,hret⟩,hcon⟩ := h6
  obtain ⟨lam,hlam,hlam',hl⟩ := site_supply hon hv hseg hcon hI hret hρ hρ'
    (A := 10^7) (by norm_num)
  refine ⟨lam,hlam,hlam',?_⟩
  intro om ho ho'
  have ho₄ : om < 1/4 := by linarith
  let p := 16/om+1
  have hp' : 16/om < p := lt_add_one _
  have hp0 := (show 0 ≤ 16/om by positivity).trans hp'.le
  obtain ⟨C₀,C,K,c,H,_,_,hK,hc,hH,hsite⟩ := hl om ho ho'
  obtain ⟨d,K₀,c₀,H',hd,hK₀,hc₀,_,htest⟩ := screen_supply hp hs hsp ho ho₄ hp' hK hc
  obtain ⟨J,D,c',hJ,hD,_,hc',hbound⟩ := hred om ho (by linarith) d K₀ c₀ hd hK₀ hc₀
  refine ⟨Absorb.stepBudget k (10^7) (2*300+3) (p+4) 1000 C₀,J,D,c',
    max 296 (max H H'), Absorb.stepBudget_one _ _ _ _ _ _, zero_lt_one.trans_le hJ,
    zero_lt_one.trans_le hD,hc',le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro X x hx
  rw [max_le_iff, max_le_iff] at hx
  have hx1 := hH.trans hx.2.1
  obtain ⟨b,w,ℓ,hlen,hℓ,hℓ',htests⟩ := hsite x hx.2.1
  let m := ⌈x^p⌉₊
  obtain ⟨hm,hm'⟩ := GridRates.ceil_bounds hp0 hx1
  have hm1 : 1 ≤ (m:ℝ) := (Real.one_le_rpow hx1 hp0).trans hm
  let R : Time := x.toNNReal + (m:Time)*ℓ
  have hR : (R:ℝ) = x + m*(ℓ:ℝ) := by
    simp only [R, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (zero_le_one.trans hx1)]
  have hxR : x < R := by
    rw [hR]
    exact lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hm1)
      (zero_lt_one.trans_le (hx1.trans hℓ)))
  have hRp : (R:ℝ) ≤ x^(p+4) := hR.trans_le
    (GridRates.radius hp0 (by linarith [hx.1]) hℓ' hm' (by positivity))
  have hmR : (m:ℝ) ≤ R := by
    rw [hR]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg m) (hx1.trans hℓ)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hx1))
  have hcX := mark_full X.hc
  refine menu_step (k := k) (C := 300) (om := om) (c₀ := d) (K₀ := K₀) (c := c₀)
    (E := 1000) (X := 1000*ℓ) hcX hp hs X.t X.sep hlen hx1 (by norm_num)
    hxR hRp hmR (by norm_num) (by linarith only [hx1,hℓ]) le_rfl
    (zero_le_one.trans hJ) le_rfl ?_ ?_
  · intro s hs₀ hst a i
    exact hbound X.Ω X.P X.N X.hc X.t s hs₀ hst X.A X.B X.sep a i k x hx1
  · intro a s hRs hst
    have hrs : R < s := hRs
    have hsc := htest (R := R) (m := m) (ℓ := (ℓ:Time)) hcX hx.1 hx.2.2
      (by simpa using hℓ) (by simpa using hℓ') hm hm' rfl hrs.le (htests X.Ω X.P X.N hcX)
    exact screen_menu hcX hp hs hcut X.sep hlen hv hx.1 hℓ rfl hrs hst hsc a k

end TetrominoDeposition.Sh.Contacts
