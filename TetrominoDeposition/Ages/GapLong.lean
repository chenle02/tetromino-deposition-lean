/-
Le Chen. One confined piece of a long flat winner attains the average reward. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapLongWinner
public import TetrominoDeposition.Ages.GapPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

private lemma above_average {n : ℕ} {q : ℕ → ℝ} {b : ℝ} (hn : 1 ≤ n)
    (hs : n*b ≤ ∑ j ∈ Finset.range n, q j) :
    ∃ j ∈ Finset.range n, b ≤ q j := by
  by_contra! h
  have he := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  have hlt := Finset.sum_lt_sum_of_nonempty he (g := fun _ => b) h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlt
  exact hlt.not_ge hs

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private lemma lower_reward {a t W q b : ℝ} {pos : Bool} (h : b ≤ q) :
    X.boxReward a t W q pos ⊆ X.boxReward a t W b pos := by
  rintro ω ⟨x,y,hx,hy,hs,cs,k,hr,hc,hq⟩
  exact ⟨x,y,hx,hy,hs,cs,k,hr,hc,h.trans hq⟩

lemma long_pieces (G : X.GapSetup ν cap) {C t : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t)
    (n : ℕ) (hn : 1 ≤ n)
    (hp : X.law.real ({ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.envelope 0 (1/8) t ≤
      X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) (C*n*X.width 0 (1/8) cap t))ᶜ)ᶜ ≤ 1/2) :
    (1:ℝ)/2 ≤ ∑ j ∈ Finset.range n, X.law.real
      (X.boxReward (((n-1-j:ℕ):ℝ)*t) t (C*n*X.width 0 (1/8) cap t)
        (t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.envelope 0 (1/8) t) true ∪
       X.boxReward (((n-1-j:ℕ):ℝ)*t) t (C*n*X.width 0 (1/8) cap t)
        (t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.envelope 0 (1/8) t) false) := by
  let W := C*n*X.width 0 (1/8) cap t
  let b := t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.envelope 0 (1/8) t
  let E := fun j : ℕ => X.boxReward (((n-1-j:ℕ):ℝ)*t) t W b true ∪
    X.boxReward (((n-1-j:ℕ):ℝ)*t) t W b false
  let A := {ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.envelope 0 (1/8) t ≤
    X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) W)ᶜ
  change X.law.real Aᶜ ≤ 1/2 at hp
  have hu : X.law.real univ ≤ X.law.real (Aᶜ ∪ ⋃ j ∈ Finset.range n, E j) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.kernel.1] with ω hω _
    by_cases h : ω ∈ A
    · have hW : 0 ≤ W := mul_nonneg (mul_nonneg (zero_le_one.trans hC)
        (Nat.cast_nonneg _)) (G.W_pos ht).le
      obtain ⟨_,q,_,_,hq,hp'⟩ := gap_pieces hω.1 hω.2 (zero_le_one.trans ht) n hW h.2
      have hs : n*b ≤ ∑ j ∈ Finset.range n, q j := by
        rw [hq]
        refine le_trans (le_of_eq ?_) h.1
        dsimp only [b]
        rw [sub_eq_add_neg 1 G.ζ,Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_one]
        ring
      obtain ⟨j,hj,hb⟩ := above_average hn hs
      exact .inr (mem_iUnion₂.mpr ⟨j,hj,union_subset_union (lower_reward hb)
        (lower_reward hb) (hp' j (Finset.mem_range.mp hj)).2⟩)
    · exact .inl h
  have h := hu.trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  refine le_trans ?_ (measureReal_biUnion_finset_le (Finset.range n) E)
  linarith only [hp,h]

end TetrominoDeposition.Ages.Diagram.GapSetup
