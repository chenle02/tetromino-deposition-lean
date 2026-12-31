/-
Le Chen. Restarting from a site with sufficient reward at a low suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowIterStep
public import TetrominoDeposition.Ages.LowStopReads
public import TetrominoDeposition.Ages.PickedPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {p s e u M K ε : ℝ} {y : ℤ} {A : Set Ω}

/-- A full shortfall larger than M + 2K forces a prefix shortfall larger
than M at every site carrying at least the stopped reward threshold. -/
lemma low_iter_prefix (h : LineInput.{v}) (hk : X.KernelInput)
    (hp : p ∈ Icc 0 s) (he : s ≤ e) (ha : X.Reads (X.future (e-p)) A)
    (hs : ∀ᵐ ω ∂X.law, ω ∈ A → -(2*K) ≤ X.score (e-p) p u y ω - p*X.speed u)
    (hi : ∀ x, X.law.real (X.lowAt (e-p) u M x (s-p)) ≤ ε) :
    X.law.real (A ∩ X.lowAt e u (M+2*K) y s) ≤ ε * X.law.real A := by
  let R := fun x : ℤ => {ω | ∃ b, X.HasScore (e-p) p u x y ω b ∧ -(2*K) ≤ b - p*X.speed u}
  let L := fun x : ℤ => X.lowAt (e-p) u M x (s-p)
  have hr (x : ℤ) : X.Reads (X.future (e-p)) (R x) := by
    have ht := sub_nonneg.mpr (hp.2.trans he)
    exact (X.future_sees h hk ht le_rfl p).test hk ht hp.1 u x y
      (fun b => -(2*K) ≤ b - p*X.speed u)
  have hl (x : ℤ) : X.Reads (X.past (e-p)) (L x) := by
    have ht : s-p ∈ Icc 0 (e-p) := ⟨sub_nonneg.mpr hp.2,sub_le_sub he le_rfl⟩
    exact lowAt_reads (X.past_sees h (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel (e-p) (s-p)).le) hk ht u M x
  refine picked_prefix h ha hr hl ?_ ?_ hi
  · filter_upwards [hk.1,hs] with ω hω hstop hA
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 (e-p) p u y
    exact ⟨x,_,hx,hstop hA⟩
  · filter_upwards [hk.1] with ω hω _ hD x hx
    obtain ⟨b,hb,hb'⟩ := hx
    change X.score (e-s) s u y ω - s*X.speed u < -(M+2*K) at hD
    change X.score (e-p-(s-p)) (s-p) u x ω - (s-p)*X.speed u < -M
    rw [show e-p-(s-p) = e-s by ring]
    linarith only [hD,hb',hb.extend_suffix hω.1 hω.2 hp.1 hp.2 he]

end TetrominoDeposition.Ages.Diagram
