/-
Le Chen. Unit (iii) AffineTails: explicit piece lists for a path split at a
sequence of cuts, listed from right window to left window (chain order). Each
piece records its window `(t0, t1]`, input `x`, output `y`, passage weight `q`,
box label `i` and box finset `J`. Built with `passage_split_int` at cuts.
-/
module

public import TetrominoDeposition.Speed.AffineTails.InnerSplit
public import TetrominoDeposition.Speed.AffineTails.PieceBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

structure Piece where
  t0 : Time
  t1 : Time
  x : ℤ
  y : ℤ
  q : ℤ
  i : ℤ
  J : Finset ℤ

def innerP (u ν g hfrac : ℝ) (p : Piece) : ℝ :=
  (p.q : ℝ) + u * ((p.x : ℝ) - p.y) - (((p.t1 : ℝ)) - p.t0) * g +
    hfrac / 2 * |(p.x : ℝ) - p.y - ν * (((p.t1 : ℝ)) - p.t0)|

def innerW (u ν g hfrac : ℝ) (a t : Time) (x y q : ℤ) : ℝ :=
  (q : ℝ) + u * ((x : ℝ) - y) - (((t : ℝ)) - a) * g +
    hfrac / 2 * |(x : ℝ) - y - ν * (((t : ℝ)) - a)|

def wP (ν : ℝ) (p : Piece) : ℝ :=
  (p.x : ℝ) - p.y - ν * (((p.t1 : ℝ)) - p.t0)

/-- Path decomposition into pieces listed from right window to left window. -/
inductive PC {n : Counts} {b : Marks} (BoxAt : Time → ℤ → Finset ℤ) :
    Time → Time → ℤ → ℤ → ℤ → List Piece → Prop
  | single {a t : Time} {x y q : ℤ} {i : ℤ} (hat : a ≤ t)
      (hyJ : y ∈ BoxAt t i) (hp : passage n b a t x y = (↑q : WithBot ℤ)) :
      PC BoxAt a t x y q [⟨a, t, x, y, q, i, BoxAt t i⟩]
  | cons {a c t : Time} {x y q : ℤ} {ps : List Piece} {z q1 q2 : ℤ} {i : ℤ}
      (hac : a ≤ c) (hct : c ≤ t)
      (hp : passage n b a t x y = (↑q : WithBot ℤ))
      (hp1 : passage n b a c x z = (↑q1 : WithBot ℤ))
      (hp2 : passage n b c t z y = (↑q2 : WithBot ℤ))
      (hq : q = q1 + q2) (hyJ : y ∈ BoxAt t i)
      (hprev : @PC n b BoxAt a c x z q1 ps) :
      PC BoxAt a t x y q ((⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) :: ps)

lemma PC.piece_spec {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {a t : Time} {x y q : ℤ} {ps : List Piece} (h : PC (n := n) (b := b) BoxAt a t x y q ps) :
    ∀ p ∈ ps, p.t0 ≤ p.t1 ∧ p.y ∈ p.J ∧
      passage n b p.t0 p.t1 p.x p.y = (↑p.q : WithBot ℤ) := by
  induction h with
  | @single t x y q i hat hyJ hp =>
      intro p hp_mem
      simp only [List.mem_singleton] at hp_mem
      subst p
      exact ⟨hat, hyJ, hp⟩
  | @cons c t x y q ps z q1 q2 i hac hct hp hp1 hp2 hq hyJ hprev ih =>
      intro p hp_mem
      rw [List.mem_cons] at hp_mem
      rcases hp_mem with hmem | hmem
      · subst p
        exact ⟨hct, hyJ, hp2⟩
      · exact ih p hmem

lemma PC.inner_le_sum {n : Counts} {b : Marks} {BoxAt : Time → ℤ → Finset ℤ}
    {u ν g hfrac : ℝ} (hh : 0 ≤ hfrac) {a t : Time} {x y q : ℤ} {ps : List Piece}
    (h : PC (n := n) (b := b) BoxAt a t x y q ps) :
    innerW u ν g hfrac a t x y q ≤ (ps.map (innerP u ν g hfrac)).sum := by
  induction h with
  | @single t x y q i hat hyJ hp =>
      simp [innerW, innerP]
  | @cons c t x y q ps z q1 q2 i hac hct hp hp1 hp2 hq hyJ hprev ih =>
      have hsplit := inner_le_sum_two (u := u) (ν := ν) (h := hfrac) (g := g)
        (a := a) (c := c) (s := t) (x := x) (z := z) (y := y) hh hq
      have hhead : innerP u ν g hfrac (⟨c, t, z, y, q2, i, BoxAt t i⟩ : Piece) =
          innerW u ν g hfrac c t z y q2 := rfl
      rw [List.map_cons, List.sum_cons, hhead]
      simp only [innerW] at hsplit ih ⊢
      linarith

lemma PC.piece_inner_bounds {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Bits) {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν hfrac g Bsc : ℝ) (hfrac_pos : 0 < hfrac)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hg : g = velocity P N (marks ∘ B) u) {BoxAt : Time → ℤ → Finset ℤ}
    {a t x y q ps} (hPC : PC (n := N ω) (b := marks (B ω)) BoxAt a t x y q ps)
    (hmax : ∀ p ∈ ps, maxScore P N B read u ν p.J (slopes2 hfrac) p.t1 (p.t0 : ℝ) ω ≤ Bsc) :
    ∀ p ∈ ps, innerP u ν g hfrac p ≤ Bsc - hfrac / 2 * |wP ν p| := by
  intro p hp
  obtain ⟨hle, hyJ, hpass⟩ := hPC.piece_spec p hp
  have h := firstInner_le_of_two_scores_pen P N B Bsc hle hfrac_pos ω g hg hgood he hpass
    (by
      have hθ : hfrac ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inr rfl
      have hw := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
        (J := p.J) (Θ := slopes2 hfrac) (t := p.t1) (x := (p.t0 : ℝ)) (ω := ω) (y := p.y) (θ := hfrac) hyJ hθ
      have hw_eq : wCT (Real.toNNReal (p.t0 : ℝ)) p.t1 = (⟨(p.t0, p.t1), hle⟩ : Window) := by
        rw [toNNReal_coe_time p.t0]
        exact wCT_eq hle
      rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν hfrac p.y _ ω hgood he] at hw
      exact le_trans hw (hmax p hp))
    (by
      have hθ : (-hfrac) ∈ slopes2 hfrac := by rw [mem_slopes2]; exact Or.inl rfl
      have hw := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν)
        (J := p.J) (Θ := slopes2 hfrac) (t := p.t1) (x := (p.t0 : ℝ)) (ω := ω) (y := p.y) (θ := -hfrac) hyJ hθ
      have hw_eq : wCT (Real.toNNReal (p.t0 : ℝ)) p.t1 = (⟨(p.t0, p.t1), hle⟩ : Window) := by
        rw [toNNReal_coe_time p.t0]
        exact wCT_eq hle
      rw [hw_eq, wScoreR_eq_winAffineScore hread_eq u ν (-hfrac) p.y _ ω hgood he] at hw
      exact le_trans hw (hmax p hp))
  exact h

lemma sum_innerP_le {u ν g hfrac Bsc : ℝ} {ps : List Piece}
    (h : ∀ p ∈ ps, innerP u ν g hfrac p ≤ Bsc - hfrac / 2 * |wP ν p|) :
    (ps.map (innerP u ν g hfrac)).sum ≤
      (ps.length : ℝ) * Bsc - hfrac / 2 * ((ps.map (fun p => |wP ν p|)).sum) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, innerP u ν g hfrac q ≤ Bsc - hfrac / 2 * |wP ν q| :=
        fun q hq => h q (by simp [hq])
      have ih' := ih hps
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
      nlinarith

end AffineTails
end TetrominoDeposition.Speed
