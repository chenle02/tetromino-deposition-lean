/-
Le Chen. Unit (iii) AffineTails: integer-shifted boxes of width `L`. Box `i` at
shift `sh` is `{y : Z | i*L ≤ y + sh < (i+1)*L}`, `L` consecutive integers within
`L` of its integer start. In the drift-adjusted coordinate `y + sh` at a cut time
piece box indices telescope with piece `w` displacements.
-/
module

public import TetrominoDeposition.Speed.AffineTails.PieceBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

variable {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
  (N : S → Counts) (B : S → Bits) {read : Counts × Marks → ScoreField}

def boxAt (L : ℕ) (sh i : ℤ) : Finset ℤ :=
  Finset.Ico (i * (L : ℤ) - sh) ((i + 1) * (L : ℤ) - sh)

def boxIdxAt (L : ℕ) (sh y : ℤ) : ℤ :=
  (y + sh) / (L : ℤ)

lemma boxAt_card {L : ℕ} (_hL : 1 ≤ L) (sh i : ℤ) : (boxAt L sh i).card = L := by
  rw [boxAt, Int.card_Ico]
  have he : (i + 1) * (L : ℤ) - sh - (i * (L : ℤ) - sh) = (L : ℤ) := by ring
  rw [he, Int.toNat_natCast]

lemma boxAt_card_real {L : ℕ} (hL : 1 ≤ L) (sh i : ℤ) : ((boxAt L sh i).card : ℝ) ≤ (L : ℝ) + 1 := by
  rw [boxAt_card hL]
  linarith

lemma boxAt_dist {L : ℕ} (_hL : 1 ≤ L) (sh i : ℤ) {y : ℤ} (hy : y ∈ boxAt L sh i) :
    |((y : ℝ)) - (((i * (L : ℤ) - sh : ℤ) : ℤ) : ℝ)| ≤ (L : ℝ) := by
  simp only [boxAt, Finset.mem_Ico, add_mul, one_mul] at hy
  have h1 : |y - (i * (L : ℤ) - sh)| ≤ (L : ℤ) := by
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast h1

lemma mem_boxAt_iff (L : ℕ) (sh i y : ℤ) :
    y ∈ boxAt L sh i ↔ i * (L : ℤ) ≤ y + sh ∧ y + sh < (i + 1) * (L : ℤ) := by
  simp only [boxAt, Finset.mem_Ico]
  omega

lemma mem_boxAt_boxIdxAt {L : ℕ} (hL : 1 ≤ L) (sh y : ℤ) : y ∈ boxAt L sh (boxIdxAt L sh y) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have h1 : ((y + sh) / (L : ℤ)) * (L : ℤ) ≤ y + sh := Int.ediv_mul_le _ (by omega)
  have h2 : y + sh < ((y + sh) / (L : ℤ) + 1) * (L : ℤ) := by
    rw [← Int.ediv_lt_iff_lt_mul hLpos]
    omega
  rw [mem_boxAt_iff, boxIdxAt]
  constructor <;> nlinarith [h1, h2]

lemma int_ediv_diff_mul_le {L z1 z2 : ℤ} (hL : 0 < L) :
    |z1 / L - z2 / L| * L ≤ |z1 - z2| + L := by
  have h1a : (z1 / L) * L ≤ z1 := Int.ediv_mul_le _ (by omega)
  have h1b : z1 < (z1 / L) * L + L := by
    have h : z1 < (z1 / L + 1) * L := by rw [← Int.ediv_lt_iff_lt_mul hL]; omega
    rw [add_mul, one_mul] at h
    exact h
  have h2a : (z2 / L) * L ≤ z2 := Int.ediv_mul_le _ (by omega)
  have h2b : z2 < (z2 / L) * L + L := by
    have h : z2 < (z2 / L + 1) * L := by rw [← Int.ediv_lt_iff_lt_mul hL]; omega
    rw [add_mul, one_mul] at h
    exact h
  have habsle : -(z1 - z2) ≤ |z1 - z2| := neg_le_abs _
  have habsge : (z1 - z2) ≤ |z1 - z2| := le_abs_self _
  rcases le_total (z1 / L) (z2 / L) with hle | hle
  · rw [abs_of_nonpos (by linarith)]
    have he : -(z1 / L - z2 / L) * L = (z2 / L) * L - (z1 / L) * L := by ring
    rw [he]
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    have he : (z1 / L - z2 / L) * L = (z1 / L) * L - (z2 / L) * L := by ring
    rw [he]
    nlinarith

lemma boxIdxAt_diff_bound {L : ℕ} (hL : 1 ≤ L) (sh z1 z2 : ℤ) :
    |boxIdxAt L sh z1 - boxIdxAt L sh z2| * (L : ℤ) ≤ |(z1 - z2)| + (L : ℤ) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have h := int_ediv_diff_mul_le (z1 := z1 + sh) (z2 := z2 + sh) hLpos
  have hd : (z1 + sh) - (z2 + sh) = z1 - z2 := by ring
  rw [hd] at h
  exact h

lemma piece_inner_le_of_maxScore_J
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac : ℝ) (hfrac_pos : 0 < hfrac) (J : Finset ℤ) {y x q : ℤ} {c t : Time} (hc : c ≤ t)
    (hy : y ∈ J) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hpass : passage (N ω) (marks (B ω)) c t x y = (↑q : WithBot ℤ))
    (g : ℝ) (hg : g = velocity P N (marks ∘ B) u)
    (Bsc : ℝ) (hmax : maxScore P N B read u ν J (slopes2 hfrac) t (c : ℝ) ω ≤ Bsc) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((t : ℝ) - c) * g +
        hfrac / 2 * |(x : ℝ) - y - ν * ((t : ℝ) - c)| ≤
      Bsc - hfrac / 2 * |(x : ℝ) - y - ν * ((t : ℝ) - c)| := by
  have hθp : hfrac ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inr rfl
  have hθn : (-hfrac) ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inl rfl
  have hw1 := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
    (J := J) (Θ := slopes2 hfrac) (t := t) (x := (c : ℝ)) (ω := ω) (y := y) (θ := hfrac) hy hθp
  have hw2 := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
    (J := J) (Θ := slopes2 hfrac) (t := t) (x := (c : ℝ)) (ω := ω) (y := y) (θ := -hfrac) hy hθn
  have hw_eq : wCT (Real.toNNReal (c : ℝ)) t = (⟨(c, t), hc⟩ : Window) := by
    rw [toNNReal_coe_time c]
    exact wCT_eq hc
  rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν hfrac y _ ω hgood he] at hw1
  rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν (-hfrac) y _ ω hgood he] at hw2
  exact firstInner_le_of_two_scores_pen P N B Bsc hc hfrac_pos ω g hg hgood he hpass
    (le_trans hw1 hmax) (le_trans hw2 hmax)

end AffineTails
end TetrominoDeposition.Speed
