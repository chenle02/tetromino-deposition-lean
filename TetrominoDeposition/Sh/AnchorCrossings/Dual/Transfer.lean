/- D1. A1 for an arbitrary continuation, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Dual.Speed
import TetrominoDeposition.Shells.Dual.Proof
import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section

open Set Filter

namespace TetrominoDeposition.Sh.Crossing

open Shells
open Variables (Scales Shape kappa)

namespace DualTransfer

variable {S : Scales} {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {q : ℝ}

/-- A narrower truncation gives the needed global lower bound. On the
intersection of the two cones the full supremum identifies both values. -/
theorem comparison (st : Dual.Standing S g) (hΦ : Parts.Continuation g Φ q) :
    ∃ (F : Shape) (B₀ : ℝ), F.Valid S g B₀ ∧
      (∀ t x, 0 < t → F.Φ t x ≤ Φ t x) ∧
      ∀ t x, 0 < t → |x| ≤ min F.q q * t → Φ t x = F.Φ t x := by
  obtain ⟨_,lam,hl,h⟩ := hΦ
  obtain ⟨B₀,_,C,_,hs⟩ := Dual.deterministicDual S g st
  obtain ⟨r,⟨F,hF,_,hslope,_⟩,hr,hpos⟩ :=
    (hs.and ((st.physical.grow.eventually_ge_atTop (C/lam)).and
      (eventually_gt_atTop (0:ℝ)))).exists
  have hl' : F.slope ≤ lam := by
    apply hslope.trans
    rw [div_le_iff₀ (st.physical.pos r hpos),mul_comm]
    exact (div_le_iff₀ hl).mp hr
  refine ⟨F,B₀,hF,?_,?_⟩
  · intro t x ht
    apply (hF.dual t x ht.le).2
    rintro _ ⟨p,hp,rfl⟩
    exact (h t x ht).1.1 (mem_image_of_mem _
      (show p ∈ Icc (-lam) lam from ⟨(neg_le_neg hl').trans hp.1,hp.2.trans hl'⟩))
  · intro t x ht hx
    have ha := hx.trans (mul_le_mul_of_nonneg_right (min_le_right F.q q) ht.le)
    have hb := hx.trans (mul_le_mul_of_nonneg_right (min_le_left F.q q) ht.le)
    exact ((h t x ht).2 ha).unique (hF.cone t x ht hb)

/-- The argument uses positive durations only. No choice of value at zero
and no sign assumption on the uncentered speed is necessary. -/
theorem estimates (st : Dual.Standing S g) (hΦ : Parts.Continuation g Φ q) :
    (∀ h x, 0 < h → 0 ≤ Φ h x) ∧
    (∀ h t x, 0 < h → h ≤ t → Φ t x ≤ Φ h x) ∧
    ∃ (C q' : ℝ) (m : ℕ), 1 ≤ C ∧ q' ∈ Ioc 0 q ∧ 1 ≤ m ∧
      ∀ᶠ t : ℝ in atTop, ∀ x,
        (S.W t ≤ |x| → S.B t * (|x| / S.W t) / C ≤ Φ t x) ∧
        (|x| ≤ q'*t → Φ t x ≤ C * S.B t * (1 + |x| / S.W t)^m) := by
  obtain ⟨F,B₀,hF,hlo,heq⟩ := comparison st hΦ
  obtain ⟨hq,lam,_,h⟩ := hΦ
  refine ⟨fun t x ht => (hF.nonneg t x ht.le).trans (hlo t x ht),?_,
    F.C,min F.q q,F.m,hF.C_ge,⟨lt_min hF.q_pos hq,min_le_right _ _⟩,hF.m_ge,?_⟩
  · intro s t x hs hst
    apply (h t x (hs.trans_le hst)).1.2
    rintro _ ⟨p,hp,rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hst (st.kappa_nonneg p)) _).trans
      ((h s x hs).1.1 (mem_image_of_mem _ hp))
  · filter_upwards [hF.linear,hF.polynomial,eventually_gt_atTop (0:ℝ)] with t hl hu ht x
    refine ⟨fun hx => (hl x hx).trans (hlo t x ht),fun hx => ?_⟩
    rw [heq t x ht hx]
    exact hu x (hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))

end DualTransfer

end TetrominoDeposition.Sh.Crossing
