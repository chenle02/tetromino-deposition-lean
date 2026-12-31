/-
Le Chen. Unit (iii) AffineTails: monotonicity of passage and uncentred lineScore
under enlarging the window `(s, t]` on `good` (and `exactDepth`) clocks, and the
penalized piece bound from the two scores at offsets `±hfrac`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.WindowLaw
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

lemma passage_mono_left {n : Counts} {b : Marks} {s r t : Time} {x y : ℤ}
    (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) :
    passage n b r t x y ≤ passage n b s t x y := by
  have h0 : (0 : WithBot ℤ) ≤ passage n b s r x x := passage_stay hn hsr
  have hj := join_bound (n := n) (b := b) hn hsr hrt (x := x) (z := x) (y := y)
  have hadd : passage n b r t x y ≤ passage n b s r x x + passage n b r t x y := by
    calc passage n b r t x y = 0 + passage n b r t x y := (zero_add _).symm
      _ ≤ passage n b s r x x + passage n b r t x y := by gcongr
  exact hadd.trans hj

lemma passage_mono_right {n : Counts} {b : Marks} {s t u : Time} {x y : ℤ}
    (hn : good n) (hst : s ≤ t) (htu : t ≤ u) :
    passage n b s t x y ≤ passage n b s u x y := by
  have h0 : (0 : WithBot ℤ) ≤ passage n b t u y y := passage_stay hn htu
  have hj := join_bound (n := n) (b := b) hn hst htu (x := x) (z := y) (y := y)
  have hadd : passage n b s t x y ≤ passage n b s t x y + passage n b t u y y := by
    calc passage n b s t x y = passage n b s t x y + 0 := (add_zero _).symm
      _ ≤ passage n b s t x y + passage n b t u y y := by gcongr
  exact hadd.trans hj

lemma passage_mono_window {n : Counts} {b : Marks} {s t s' t' : Time} {x y : ℤ}
    (hn : good n) (hst : s ≤ t) (hss' : s' ≤ s) (htt' : t ≤ t') :
    passage n b s t x y ≤ passage n b s' t' x y := by
  have h1 := passage_mono_right (n := n) (b := b) (x := x) (y := y) hn hst htt'
  have h2 := passage_mono_left (n := n) (b := b) (x := x) (y := y) hn hss' (le_trans hst htt')
  exact le_trans h1 h2

lemma lineScore_mono_window {n : Counts} {b : Marks} {y : ℤ} {s t s' t' : Time} {u : ℝ}
    (hn : good n) (he : exactDepth n) (hst : s ≤ t) (hss' : s' ≤ s) (htt' : t ≤ t') :
    lineScore n b y ⟨(s, t), hst⟩ .output u ≤ lineScore n b y ⟨(s', t'), le_trans hss' (le_trans hst htt')⟩ .output u := by
  have hmax1 := score_is_max (b := b) (z := y) (w := ⟨(s, t), hst⟩) (side := .output) (u := u) hn he
  have hmax2 := score_is_max (b := b) (z := y) (w := ⟨(s', t'), le_trans hss' (le_trans hst htt')⟩)
    (side := .output) (u := u) hn he
  obtain ⟨⟨i, q⟩, hmem, heq⟩ := hmax1.1
  simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish] at hmem
  have hple := passage_mono_window (n := n) (b := b) (x := y + i) (y := y) hn hst hss' htt'
  rw [hmem] at hple
  have hne : passage n b s' t' (y + i) y ≠ (⊥ : WithBot ℤ) := by
    intro hb
    rw [hb] at hple
    exact absurd hple (by simp)
  obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp hne
  have hqq' : q ≤ q' := by
    rw [← hq', WithBot.coe_le_coe] at hple
    exact hple
  have hmem2 : (i, q') ∈ choices n b y (⟨(s', t'), le_trans hss' (le_trans hst htt')⟩ : Window) .output := by
    simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
    exact hq'.symm
  have hle2 := hmax2.2 (mem_image_of_mem (pay .output u) hmem2)
  rw [pay_output_sub] at hle2
  have hpay1 : pay .output u (i, q) = (q : ℝ) + u * (i : ℝ) := pay_output_sub u i q
  rw [hpay1] at heq
  have hqq'R : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq'
  have hline1 : lineScore n b y (⟨(s, t), hst⟩ : Window) .output u = (q : ℝ) + u * (i : ℝ) := heq.symm
  rw [hline1]
  linarith

/-- Penalized form of the two-score piece bound: with both window scores at offsets
`±hfrac` at most `C₂L`, the first-conjunct inner expression is at most
`C₂L - (hfrac/2)|w|`. -/
lemma firstInner_le_of_two_scores_pen {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) {u ν hfrac : ℝ} {y x q : ℤ} {a s : Time}
    (C₂L : ℝ) (has : a ≤ s) (_hfrac_pos : 0 < hfrac) (ω : S) (g : ℝ)
    (hg : g = velocity P N (marks ∘ B) u)
    (hn : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) a s x y = (↑q : WithBot ℤ))
    (h1 : winAffineScore P N B u ν hfrac y ⟨(a, s), has⟩ ω ≤ C₂L)
    (h2 : winAffineScore P N B u ν (-hfrac) y ⟨(a, s), has⟩ ω ≤ C₂L) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
      hfrac / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)| ≤ C₂L - hfrac / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)| := by
  subst g
  have hp1 := centred_pay_le_winAffineScore P N B (u := u) (ν := ν) (θ := hfrac)
    (y := y) (x := x) (q := q) (w := (⟨(a, s), has⟩ : Window)) ω hn he hpass
  have hp2 := centred_pay_le_winAffineScore P N B (u := u) (ν := ν) (θ := -hfrac)
    (y := y) (x := x) (q := q) (w := (⟨(a, s), has⟩ : Window)) ω hn he hpass
  have hp1' := hp1.trans h1
  have hp2' := hp2.trans h2
  rcases le_total (0 : ℝ) ((x : ℝ) - y - ν * ((s : ℝ) - a)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    dsimp only at hp1' hp2'
    nlinarith [hp1', hp2']
  · rw [abs_of_nonpos hneg]
    dsimp only at hp1' hp2'
    nlinarith [hp1', hp2']

end AffineTails
end TetrominoDeposition.Speed
