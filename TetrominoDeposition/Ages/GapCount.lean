/-
Le Chen. A high score with little variation requires one exceptional box list. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapCountLists
public import TetrominoDeposition.Ages.GapBoxMean
public import TetrominoDeposition.Ages.GapBoxExp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma low_variation (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ᶠ t : ℝ in atTop,
      X.mean t 0 ≤ t*X.speed 0-c*X.envelope 0 (1/8) t →
      X.law.real {ω | ∃ x : ℕ → ℤ, ∃ q : ℕ → ℝ, x 0 = 0 ∧
        (∑ j ∈ Finset.range n, |(x (j+1):ℝ)-x j|) ≤ δ*n*X.width 0 (1/8) cap t ∧
        (n:ℝ)*(t*X.speed 0-c/4*X.envelope 0 (1/8) t) ≤ ∑ j ∈ Finset.range n, q j ∧
        ∀ j < n, X.HasScore (((n-1-j:ℕ):ℝ)*t) t 0 (x (j+1)) (x j) ω (q j)} ≤ 1/4 := by
  obtain ⟨ρ,hρ,hmean⟩ := G.box_mean hc
  obtain ⟨d,hd,hbox⟩ := G.box_exp (half_pos hc)
  obtain ⟨δ,hδ,N,hlist⟩ := gap_count_lists hd
  refine ⟨δ*ρ,mul_pos hδ hρ.1,N,?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop (1:ℝ),hmean] with t ht hm
  intro hloss
  obtain ⟨L,F,hL,hF,hw,hcover⟩ := hlist n hn _ (mul_pos hρ.1 (G.W_pos ht))
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let E (y : ℕ → ℤ) := {ω | (n:ℝ)*(t*X.speed 0-c/4*X.envelope 0 (1/8) t) ≤
    ∑ j ∈ Finset.range n, (F y j).sup' (hF y j) (fun i => X.score (a j) t 0 i ω)}
  have he (y : ℕ → ℤ) (_ : y ∈ L) : X.law.real (E y) ≤ Real.exp (-d*n) := by
    have hr := mul_le_of_le_one_left (G.W_pos ht).le hρ.2
    have hp := hbox ht n (F y) (hF y)
      (fun j _ i hi l hl => (hw y j i hi l hl).trans hr)
      (fun j _ => hm hloss (F y j) (hF y j) (hw y j))
    rw [show c/2/2 = c/4 by ring] at hp
    exact hp
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := X.law) L E).trans
    ((Finset.sum_le_sum he).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.kernel.1] with ω hω h
    obtain ⟨x,q,hx,hv,hs,hq⟩ := h
    obtain ⟨y,hy,hy'⟩ := hcover x hx (hv.trans_eq (by ring))
    refine mem_iUnion₂.mpr ⟨y,hy,hs.trans (Finset.sum_le_sum ?_)⟩
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ((hq j hj').le_score hω.1 hω.2).trans
      (Finset.le_sup' (fun i => X.score (a j) t 0 i ω) (hy' j hj'))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact hL

end TetrominoDeposition.Ages.Diagram.GapSetup
