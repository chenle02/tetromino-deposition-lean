/-
Le Chen. Unit (iii) AffineTails lower tail: raw centred piece reward bounded by
`wScoreR` on the piece window, pure two-piece shortfall algebra combining the
suffix `-A*D` and `A*D - (h/2)*t` bounds with the prefix bound into `-A*D/4`, and
existence of a maximizing passage witness attaining `lineScore` on `good` and
`exactDepth`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.PrefixBound
public import TetrominoDeposition.Speed.AffineTails.WindowLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma rc_le_wScoreR {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {a t : Time} (hat : a ≤ t) {x y q : ℤ} {ω : S}
    (hgood : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) a t x y = (↑q : WithBot ℤ)) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((t : ℝ) - a) * velocity P N (marks ∘ B) u ≤
      wScoreR P N B read u ν 0 y (wCT a t) ω := by
  rw [wCT_eq hat, wScoreR_eq_winAffineScore hread_eq u ν 0 y _ ω hgood he]
  have h := centred_pay_le_winAffineScore (u := u) (ν := ν) (θ := 0) P N B ω hgood he
    (w := (⟨(a, t), hat⟩ : Window)) (by exact hpass)
  simpa [winAffineScore] using h

lemma shortfall_combine_arith {A D t rc_l rc_r hfrac : ℝ} (hA : (16 : ℝ) ≤ A) (hD : 0 < D)
    (hh : 0 < hfrac) (hr1 : rc_r ≤ -(A * D)) (hr2 : rc_r + (hfrac / 2) * t ≤ A * D)
    (hl : rc_l ≤ (A / 8 + 9 / 8) * D + (hfrac / 8) * t) :
    rc_l + rc_r ≤ -(A * D / 4) := by
  have hAD := mul_le_mul_of_nonneg_right hA hD.le
  by_cases hb : t ≤ 4 * A * D / hfrac
  · have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ hfrac / 8 by linarith)
    have hval : (hfrac / 8) * (4 * A * D / hfrac) = A * D / 2 := by
      field_simp
      ring
    rw [hval] at hmul
    nlinarith only [hr1, hl, hmul, hAD, hD.le]
  · have htb : 4 * A * D / hfrac ≤ t := le_of_lt (lt_of_not_ge hb)
    have hmul := mul_le_mul_of_nonneg_left htb (show (0 : ℝ) ≤ 3 * hfrac / 8 by linarith)
    have hval : (3 * hfrac / 8) * (4 * A * D / hfrac) = 3 * (A * D) / 2 := by
      field_simp
      ring
    rw [hval] at hmul
    nlinarith only [hr2, hl, hmul, hAD, hD.le]

lemma max_witness_passage {n : Counts} {b : Marks} {y : ℤ} {w : Window} {u : ℝ}
    (hn : good n) (he : exactDepth n) :
    ∃ (x q : ℤ), passage n b w.val.1 w.val.2 x y = (↑q : WithBot ℤ) ∧
      (q : ℝ) + u * ((x : ℝ) - y) = lineScore n b y w .output u := by
  have hmax := score_is_max (side := EndFixed.output) (u := u) (z := y) (w := w) (b := b) hn he
  obtain ⟨p, hp, hpay⟩ := hmax.1
  obtain ⟨i, q⟩ := p
  have hmem : (i, q) ∈ choices n b y w .output := hp
  have hmem2 : ((y + i) - y, q) ∈ choices n b y w .output := by
    have hxi : y + i - y = i := by ring
    rw [hxi]
    exact hmem
  have hmp := (mem_choices_output (x := y + i) (y := y) (q := q) (n := n) (b := b) (w := w)).mp hmem2
  refine ⟨y + i, q, ?_, ?_⟩
  · have hxi : (y + i) - y = i := by ring
    exact hmp
  · have hpay' : (q : ℝ) + u * (i : ℝ) = lineScore n b y w .output u := by
      have hp2 : pay .output u (i, q) = lineScore n b y w .output u := hpay
      rw [pay_output_sub] at hp2
      exact hp2
    have hdiff : ((y + i : ℤ) : ℝ) - (y : ℝ) = (i : ℝ) := by push_cast; ring
    rw [hdiff]
    exact hpay'

end AffineTails
end TetrominoDeposition.Speed
