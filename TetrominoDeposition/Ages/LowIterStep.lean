/-
Le Chen. The fall of the centred score up to the first low suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxTail
public import TetrominoDeposition.Ages.GuardPenaltyStep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {p q e s u K : ℝ} {y : ℤ} {G : Finset ℝ}

/-- Prepend a nonnegative physical stay at a winning start. The only
possible fall comes from the deterministic centring. -/
lemma low_step_le (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hp : 0 ≤ p) (hpq : p ≤ q) (he : q ≤ e) (u : ℝ) (y : ℤ) :
    X.score (e-p) p u y ω - p*X.speed u - (q-p)*(X.drift+X.speed u) ≤
      X.score (e-q) q u y ω - q*X.speed u := by
  obtain ⟨x,hx⟩ := score_winner hn hd (e-p) p u y
  have hs : 0 - X.drift*(q-p) ≤ X.score (e-q) (q-p) u x ω :=
    sub_le_sub (mul_nonneg X.d_pos.le (lineScore_nonneg hn hd)) le_rfl
  linarith only [hs,hx.extend_suffix hn hd hp hpq he]

lemma low_fine_grid (X : Diagram Ω) (hs : 0 ≤ s) (hK : 0 < K) (u : ℝ) :
    ∃ G : Finset ℝ, 0 ∈ G ∧ s ∈ G ∧ (∀ p ∈ G, p ∈ Icc 0 s) ∧
      ∀ p q, GridStep G p q → (q-p)*(X.drift+X.speed u) ≤ K := by
  have hv := add_pos_of_nonneg_of_pos (abs_nonneg (X.drift+X.speed u)) zero_lt_one
  obtain ⟨m,hm⟩ := (gridStep_mesh hs (div_pos hK hv)).exists
  refine ⟨suffixGrid s m,zero_mem_suffixGrid _ _,end_mem_suffixGrid _ _,
    fun _ hp => suffixGrid_bounds hs hp,?_⟩
  intro p q hpq
  have hb := (le_abs_self (X.drift+X.speed u)).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hpq.le)).trans
    ((lt_div_iff₀ hv).mp (hm p q hpq)).le

lemma low_first_lower (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hK : 0 < K) (h₀ : 0 ∈ G) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (hf : ∀ s t, GridStep G s t → (t-s)*(X.drift+X.speed u) ≤ K) (p : G)
    (hl : ω ∈ firstOn (fun t : G => X.lowAt e u K y t) p) :
    -(2*K) ≤ X.score (e-p) p u y ω - p*X.speed u := by
  obtain ⟨hp,he⟩ := hG p p.property
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz,score_instant hn hd,zero_mul,sub_zero]
    linarith only [hK]
  obtain ⟨s,hsp,hs⟩ := gridStep_prev h₀ p.property hpos
  have hc : -K ≤ X.score (e-s) s u y ω - s*X.speed u :=
    le_of_not_gt (hl.2 ⟨s,hs.left⟩ hsp)
  linarith only [hc,hf s p hs,low_step_le hn hd (hG s hs.left).1 hs.le he u y]

end TetrominoDeposition.Ages.Diagram
