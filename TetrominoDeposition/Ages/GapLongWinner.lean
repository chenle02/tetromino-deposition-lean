/-
Le Chen. A high flat score with all its maximizing routes confined. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
import TetrominoDeposition.Ages.WinnerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

private lemma quarter {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ z : ℝ, 1 ≤ z ∧ D * Real.exp (-d*z) ≤ 1/4 := by
  let z := max 1 (4*D/d)
  have hz : 4*D ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hz,Real.add_one_le_exp (d*z)]

private lemma stretch {b B r z C L : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (h : B/b ≤ L*r) (hc : z*L ≤ C) : z*B ≤ C*r*b := by
  calc
    z*B ≤ z*(L*r*b) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp h) hz
    _ = z*L*r*b := by ring
    _ ≤ C*r*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr) hb.le

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma long_winner (G : X.GapSetup ν cap) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ n : ℕ, 1 ≤ n →
      X.law.real ({ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.envelope 0 (1/8) t ≤
        X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) (C*n*X.width 0 (1/8) cap t))ᶜ)ᶜ ≤ 1/2 := by
  obtain ⟨z,hz,pz⟩ := quarter G.hk G.K
  obtain ⟨w,hw,pw⟩ := quarter G.hd G.D
  let C := max 1 (max (z*G.K*G.L) (G.D*w*G.L))
  have hC : z*G.K*G.L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : G.D*w*G.L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro t ht n hn
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have hT : t ≤ n*t := le_mul_of_one_le_left h0.le (by exact_mod_cast hn)
  obtain ⟨_,hB,_,hW,_⟩ := G.ratios t ht (n*t) hT
  rw [mul_div_cancel_right₀ _ h0.ne'] at hB hW
  obtain ⟨l,D,_,_,_,_,hD,_,tail,_⟩ := flat_terminal G.scores G.ha G.horizons (ht.trans hT)
  have hb : z*D ≤ C*(n:ℝ)^(1-G.ζ)*X.envelope 0 (1/8) t := by
    refine (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hz)).trans ?_
    rw [← mul_assoc]
    exact stretch (G.B_pos ht) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (zero_le_one.trans hz) G.hK.le) hB hC
  have hr := stretch (G.W_pos ht) (Nat.cast_nonneg n)
    (mul_nonneg G.hD.le (zero_le_one.trans hw)) hW hC'
  have hs := (winner_shortfall G.line tail (h0.le.trans hT) hz 0).trans pz
  have hp := (G.stat.1 (n*t) (ht.trans hT) w hw).trans pw
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  intro ω hω
  by_cases he : ω ∈ X.leaves (n*t) (C*n*X.width 0 (1/8) cap t)
  · obtain ⟨s,hst,i,q,hi,hq⟩ := he
    exact .inr ⟨s,hst,i,q,hr.trans_lt hi,hq⟩
  · exact .inl (hb.trans_lt (lt_sub_comm.mp (lt_of_not_ge fun h => hω ⟨h,he⟩)))

end TetrominoDeposition.Ages.Diagram.GapSetup
