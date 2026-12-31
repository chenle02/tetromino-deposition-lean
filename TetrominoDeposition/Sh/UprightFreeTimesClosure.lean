/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Tail
public import TetrominoDeposition.Sh.UprightFree.Moment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Shells Shells.Variables Upright Upright.A2

universe u

/-- The same local reader gives the attained maximum, its all-level
tail and the exponential moment with distance decay. -/
theorem uprightFreeTimes : UprightFreeTimes.{u} := by
  intro hp S g hg hv ht hc
  obtain ⟨K,c₁,c₂,s₁,hK,h₁,h₂,hs₁,hbound⟩ := strict_tests hp hg ht hc
  refine ⟨2*K,c₁,c₂,c₁/2,c₂/2,s₁,by linarith,h₁,h₂,half_pos h₁,half_lt_self h₁,
    half_pos h₂,hs₁,?_⟩
  intro s hs e z i j
  have hs' := zero_lt_one.trans_le ((hg.t₀_ge.trans hs₁).trans hs)
  have hb := hg.pos s hs'
  obtain ⟨Z,hm,hz,hl,hw⟩ := A2.reader S (g 0) (c₁/2) e s z i j (half_pos h₁) hb
  have cert (n : Counts) (hn : good n) :
      FreeMaximum S (g 0) (c₁/2) e s z i j n (Z n) ∧
      ∀ b, SomeHit S (g 0) e s z i j b n ↔ Real.exp (c₁/2*(b / S.B s)) < Z n := by
    obtain ⟨w,hw',hnn,he⟩ := attainment hp hv (half_pos h₁) hs' hb e z i j hn
    rw [hw n w hn.1 hnn he]
    exact ⟨hw',he⟩
  refine ⟨Z,hm,hz,fun n m hn hm he => hl n m hn hm (same_hits hn hm he),
    fun n hn => (cert n hn).1,?_⟩
  intro Ω _ P _ N hn
  have ht' : ∀ h : ℝ, P.real {ω | Real.exp (c₁/2*h) ≤ Z (N ω)} ≤
      min 1 (K * Real.exp (-c₁*h-c₂*|(i:ℝ)-j|)) := by
    intro h
    refine le_trans ?_ (hbound s hs e z i j Ω P N hn h)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [(hp.search.2 Ω P N hn).1] with ω hω hh
    apply ((cert _ hω.1).2 _).mpr
    rw [mul_div_cancel_right₀ _ hb.ne']
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (sub_lt_self _ zero_lt_one) (half_pos h₁))).trans_le hh
  refine ⟨?_, tail_mean (Z := Z ∘ N) (c₂ := c₂) (d := |(i:ℝ)-j|)
    hK h₁ (hm.comp hn.1) (fun _ => hz _) ht'⟩
  intro h
  exact (ht' h).trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))

end TetrominoDeposition.Sh
