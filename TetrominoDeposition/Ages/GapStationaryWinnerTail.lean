/-
Le Chen. The three flat exceptions at a deterministic probe and at zero. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapStationaryWinnerCross
public import TetrominoDeposition.Ages.WinnerTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {y : ℤ} {t l D z c C : ℝ}

def probeFailure (X : Diagram Ω) (t l D z : ℝ) (y : ℤ) : Set Ω :=
  X.excess 0 t l D 0 t z 0 0 ∪
    ({ω | z*D < t*X.speed 0 - X.score 0 t 0 y ω} ∪
      {ω | ∃ i : ℤ, X.HasScore 0 t 0 i y ω (X.score 0 t 0 y ω) ∧
        (4*z)*(D/l) < |(i:ℝ)-y-0*t|})

lemma probeFailure_bound (h : LineInput.{v}) (htail : X.Tails c C 0 t l D 0)
    (ht : 0 ≤ t) (hl : 0 < l) (hD : 0 < D) (hz : 1 ≤ z) (y : ℤ) :
    X.law.real (probeFailure X t l D z y) ≤ 4*C*Real.exp (-c*z) := by
  have he := (htail t le_rfl z hz).1 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD hl).le)
  have hs := winner_shortfall h htail ht hz y
  have hw := winner_tail h htail hl ht hD hz y
  refine (measureReal_union_le _ _).trans ((add_le_add he
    ((measureReal_union_le _ _).trans (add_le_add hs hw))).trans_eq ?_)
  ring

lemma beyond_output {P : Profile ℝ} {ω : Ω} {H B : ℝ}
    (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ht : 0 ≤ t) (hB : 0 < B) (hH : 0 < H) (hl : H ≤ l) (hD : 0 < D) (hz : 1 ≤ z)
    (hy : 8*B+32*(z*D) ≤ |(y:ℝ)| * H) (hb : (P,ω) ∈ beyond X t y)
    (hf : ω ∉ probeFailure X t l D z y) :
    B + (1/8)*|(y:ℝ)| * H < repin (X.evolve t P ω) y := by
  obtain ⟨i,hi⟩ := score_winner hn hd 0 t 0 y
  have hc : |(i:ℝ)-y| ≤ (4*z)*(D/l) := by
    apply le_of_not_gt
    intro hfar
    exact hf (.inr (.inr ⟨i,hi,by simpa only [zero_mul,sub_zero] using hfar⟩))
  obtain ⟨hi',hs⟩ := beyond_distance hB hH hl hD hz hy hc
  obtain ⟨p,hp,hp'⟩ := beyond_exchange h hn hd hb hi' hi
  have he : p - t*X.speed 0 + (l/2)*|(i:ℝ)| ≤ z*D := by
    apply le_of_not_gt
    intro hbig
    exact hf (.inl ⟨t,⟨ht,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,i,p,by rw [sub_self]; exact hp,
      by simpa only [Int.cast_zero,zero_mul,sub_zero] using hbig⟩)
  have hw : t*X.speed 0 - X.score 0 t 0 y ω ≤ z*D :=
    le_of_not_gt fun hsmall => hf (.inr (.inl hsmall))
  linarith only [hs,he,hw,hy,hp',hB,mul_pos (zero_lt_one.trans_le hz) hD]

end GapRow

end TetrominoDeposition.Ages.Diagram
