/-
Le Chen. Exchanging a stationary winner and a flat probe at a distant endpoint. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Ages.RecordExchangeScore
public import TetrominoDeposition.Ages.GapRow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

/-- The signed endpoint y probes starts beyond twice its distance from zero. -/
def beyond (X : Diagram Ω) (t : ℝ) (y : ℤ) : Set (Profile ℝ × Ω) :=
  {z | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 t 0 x 0 z.2 q ∧
    X.evolve t z.1 z.2 0 = z.1 x + q ∧ 2*|(y:ℝ)| < |(x:ℝ)| ∧
    ((0 < y ∧ 0 < x) ∨ (y < 0 ∧ x < 0))}

lemma beyond_exchange {P : Profile ℝ} {ω : Ω} {y i : ℤ} {t : ℝ}
    (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hb : (P,ω) ∈ beyond X t y) (hi : |(i:ℝ)| ≤ 2*|(y:ℝ)|)
    (hw : X.HasScore 0 t 0 i y ω (X.score 0 t 0 y ω)) :
    ∃ p, X.HasScore 0 t 0 i 0 ω p ∧
      X.score 0 t 0 y ω - p ≤ repin (X.evolve t P ω) y := by
  obtain ⟨x,q,hq,he,hx,hs⟩ := hb
  change X.evolve t P ω 0 = P x + q at he
  have hx' := hi.trans_lt hx
  obtain ⟨p,r,hp,hr,hle⟩ : ∃ p r, X.HasScore 0 t 0 i 0 ω p ∧
      X.HasScore 0 t 0 x y ω r ∧ q + X.score 0 t 0 y ω ≤ p+r := by
    rcases hs with ⟨hy,hx₀⟩ | ⟨hy,hx₀⟩
    · rw [abs_of_pos (Int.cast_pos.mpr hx₀)] at hx'
      have hix : (i:ℝ) ≤ x := (le_abs_self _).trans hx'.le
      exact exchange_scores h hn hy (Int.cast_le.mp hix) hq hw
    · rw [abs_of_neg (Int.cast_lt_zero.mpr hx₀)] at hx'
      have hxi : (x:ℝ) ≤ i := neg_le_neg_iff.mp ((neg_le_abs _).trans hx'.le)
      obtain ⟨r,p,hr,hp,hle⟩ := exchange_scores h hn hy (Int.cast_le.mp hxi) hw hq
      exact ⟨p,r,hp,hr,by linarith only [hle]⟩
  refine ⟨p,hp,?_⟩
  rw [repin,he]
  linarith only [hle,(evolve_output h hn hd t P y).1 x r hr]

lemma beyond_distance {i y : ℤ} {B H D l z : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hl : H ≤ l) (hD : 0 < D) (hz : 1 ≤ z)
    (hy : 8*B+32*(z*D) ≤ |(y:ℝ)| * H) (hi : |(i:ℝ)-y| ≤ (4*z)*(D/l)) :
    |(i:ℝ)| ≤ 2*|(y:ℝ)| ∧ |(y:ℝ)| * H ≤ |(i:ℝ)| * l + 4*z*D := by
  have hl' := hH.trans_le hl
  rw [← mul_div_assoc,le_div_iff₀ hl'] at hi
  have hs := mul_le_mul_of_nonneg_left hl (abs_nonneg (y:ℝ))
  have hh := mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub (i:ℝ) y) hl'.le
  have hu' : |(|(i:ℝ)|-|(y:ℝ)|)*l| ≤ 4*z*D := by
    rw [abs_mul,abs_of_pos hl']
    exact hh.trans hi
  have hu := abs_le.mp hu'
  constructor
  · apply (mul_le_mul_iff_left₀ hl').mp
    linarith only [hu.2,hB,hy,hs,mul_pos (zero_lt_one.trans_le hz) hD]
  · linarith only [hu.1,hs]

end GapRow

end TetrominoDeposition.Ages.Diagram
