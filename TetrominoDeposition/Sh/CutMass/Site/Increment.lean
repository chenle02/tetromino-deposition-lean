/- Le Chen. V.4. Two signs of the Q9 flat increment. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Route
public import TetrominoDeposition.Sh.CutMass.Site.Tail
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

universe u

lemma increments {C : ℝ → ℝ} (hf : AnchorFlatMoments.{u} C)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (hs : ∀ i, Clocks P (fun ω => shift i (N ω)))
    (hr : ∀ (i x : ℤ) (n : Counts) (T : Time), flatPay (shift i n) T x = flatPay n T (x+i))
    {T : Time} (ht : 0 < T) {q A : ℝ} (hq : 1 ≤ q) (hC : 0 < C q) (hA : 1 ≤ A)
    (i : ℤ) (hi : |(i : ℝ)| ≤ A^2) :
    let f := fun ω => flatPay (N ω) T i - flatPay (N ω) T 0
    MemLp f (ENNReal.ofReal q) P ∧ lpNorm f (ENNReal.ofReal q) P ≤ C q*A := by
  have hA' := zero_le_one.trans hA
  have step {M : Ω → Counts} (hM : Clocks P M) (k : ℕ) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ A^2) :
      let f := fun ω => flatPay (M ω) T k - flatPay (M ω) T 0
      MemLp f (ENNReal.ofReal q) P ∧ lpNorm f (ENNReal.ofReal q) P ≤ C q*A := by
    obtain ⟨hm,hl⟩ := hf q hq k hk Ω P M hM T ht
    exact ⟨hm,hl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hA',hk'⟩) hC.le)⟩
  rcases lt_trichotomy i 0 with h|rfl|h
  · let k := (-i).toNat
    have hk : (k : ℤ) = -i := by dsimp [k]; omega
    have hb : (k : ℝ) ≤ A^2 := by
      rw [← Int.cast_natCast,hk,Int.cast_neg]
      exact (neg_le_abs _).trans hi
    obtain ⟨hm,hl⟩ := step (hs i) k (by omega) hb
    simp only [hr,hk,neg_add_cancel,zero_add] at hm hl
    have hp := hm.neg
    have hp' := (lpNorm_neg _ _ _).trans_le hl
    simpa only [Pi.neg_def,neg_sub] using And.intro hp hp'
  · simp only [sub_self]
    exact ⟨MemLp.zero,by simpa using mul_nonneg hC.le hA'⟩
  · have hk : (i.toNat : ℤ) = i := by omega
    have hb : (i.toNat : ℝ) ≤ A^2 := by
      rw [← Int.cast_natCast,hk]
      exact (le_abs_self _).trans hi
    simpa only [hk] using step hn i.toNat (by omega) hb

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
