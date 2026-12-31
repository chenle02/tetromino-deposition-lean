/-
Le Chen. T:sh-order. A return meeting both price tests pays the old weight. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Exclusions
public import TetrominoDeposition.Sh.Contacts.Charge
public import TetrominoDeposition.Sh.Contacts.Persistence

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open AnchorTest (band)
variable {n m : Counts} {t s u ℓ : Time} {i a : ℤ} {w v b h ε C D R X : ℝ} {A B : Sources}

lemma Control.charged (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hs0 : 0 < s) (hst : s ≤ t) (hAB : Separated A B)
    (hl : 1000 ≤ b * ℓ) (hr : (s : ℝ) - R ≤ u) {L : ℕ} (hL : 4 * b * ℓ ≤ L)
    (hsuc : Both n t s A B a (jointBest m t A B a + 0.999 * b * ℓ)) :
    (s : ℝ) ∈ chargedCuts n t A B a L R := by
  have hlo := (hsuc.le_classes hp hs hn hst hAB.1 hAB.2.1).1.trans
    (le_max_left (classBest n t A) (classBest n t B + a))
  have hhi := jointBest_le hAB (H.upper hp hs hn hm t) a
  obtain ⟨z,hz,hz',hmark⟩ := slab_marked hl hlo hhi
    (show (s : ℝ) ∈ Ioc 0 (t : ℝ) from ⟨hs0,hst⟩)
    (by rwa [Real.toNNReal_coe]) (fun r hrt hru =>
      H.no_both hp hs hc hn hm (Real.toNNReal_le_iff_le_coe.mpr hrt.2)
        (Real.toNNReal_le_iff_le_coe.mpr hru.le) hAB a) hr
  exact ⟨z,hz,by exact_mod_cast hz'.trans hL,hmark⟩

/-- The continuation bound is uniform over all sites, so all prices in
the earlier integral are covered by this same redraw. -/
lemma Control.paid (H : Control n m u ℓ i w v b h ε C)
    (hp : PathMaxima) (hs : ScoreMaxima) (hc : CutLaw) (hn : good n) (hm : good m)
    (hs0 : 0 < s) (hst : s ≤ t) (hAB : Separated A B)
    (hl : 1000 ≤ b * ℓ) (hr : (s : ℝ) - R ≤ u) {L : ℕ} (hL : 4 * b * ℓ ≤ L)
    (hsuc : Both n t s A B a (jointBest m t A B a + 0.999 * b * ℓ))
    (he : SamePrefix m n s t) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (wait : ∀ x : Time, u ≤ x → x ≤ u + ℓ → ∀ z ∈ band i w,
      continuation m x z ≤ continuation m u z + D * ((ℓ : ℝ) + h))
    (hX : h + 2 * max (D * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) ≤ X) (k : ℕ) :
    weight m t A B a h k s ≤ charge n t A B a L R k X s := by
  have hm' := H.charged hp hs hc hn hm hs0 hst hAB hl hr hL hsuc
  have hd (z : ℤ) : |continuation n s z - continuation m s z| ≤
      max (D * ((ℓ : ℝ) + h)) (3.001 * b * ℓ) := by
    apply abs_le.mpr
    constructor
    · refine (neg_le_neg (le_max_left _ _)).trans ?_
      linarith only [continuation_wait hp hs hn hm H.change hD hh wait s z]
    · exact (sub_le_iff_le_add'.mpr (H.upper hp hs hn hm s z)).trans (le_max_right _ _)
  unfold charge weight
  rw [indicator_of_mem hm']
  by_cases hcontact : Contact m t s A B a h
  · rw [indicator_of_mem hcontact]
    exact pow_le_pow_left₀ bot_le ((he.earlier_le hp hs hm hn hd hX A B).trans
      (earlier_le n t s A B X)) k
  · rw [indicator_of_notMem hcontact]
    exact bot_le

end TetrominoDeposition.Sh.Contacts
