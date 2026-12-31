/- Le Chen. T:sh-order, I14d, J1. Aligned arrays give equal weights in the two assignments.
Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightFirstProofRead

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical Shells Anchor
open Exchange (Pairs System Cut view)
open Shells.Variables (radius side)

variable {t : Swap.Trial} {x : Pairs} {G : Set Pairs} {j : ℕ}

lemma cap_pos : 0 < t.L := by
  have : (0 : ℝ) ≤ t.n := Nat.cast_nonneg _
  exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _

lemma offset_of {X Y : ℤ → Set ℝ} {I : Set ℤ} (h : Shifted X Y I) : Windows.Offset X Y I := by
  obtain ⟨c,h⟩ := h
  refine ⟨c, fun i hi => ?_⟩
  obtain ⟨m,h1,h2⟩ := h i hi
  exact ⟨↑m, .inr ⟨m,h1,rfl⟩, .inr ⟨m+c,h2,rfl⟩⟩

lemma pieces (hg : t.B.Geometry) (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : x ∈ G)
    (hl : ∀ k l, Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l)
      (assigned t j x k l)) {l : Bool} (ha : aligned t j x l) :
    Windows.Agree (windows t.B j) (assigned t j x true l) (assigned t j x false l) := by
  intro s i e h1 h2 h3
  have hr : (0 : ℝ) < radius j := by unfold radius; positivity
  have b1 : -(t.B.h * radius j) ≤ s := Prod.Lex.monotone_fst _ _ h1
  have b2 : s ≤ t.B.h * radius j := Prod.Lex.monotone_fst _ _ h2
  have ht : |s| ≤ radius j := (abs_le.mpr ⟨b1,b2⟩).trans
    (mul_le_of_le_one_left hr.le (by linarith [hg.2.2.1.2]))
  have hp : |(i:ℝ)| ≤ t.B.D * t.B.S.W (radius j) := by
    change |(i:ℝ)| < t.B.D / 2 * t.B.S.W (radius j) at h3
    linarith [abs_nonneg (i:ℝ)]
  have key (k : Bool) : Launch (assigned t j x k l).axis s (i,e) ↔
      Launch (side l (t.viewAt x)) s (i,e) := by
    obtain ⟨-,-,h4,-,-,h5⟩ := (ha.1 k).2.1
    have c1 : -(assigned t j x k l).cut.1 ≤ s := Prod.Lex.monotone_fst _ _ (h4.trans h1)
    have c2 : s < (assigned t j x k l).rest := by
      rcases Prod.Lex.toLex_le_toLex.mp (h2.trans h5) with h|h
      · exact h
      · exact absurd h.2 (by simp)
    exact (hl k l s (i,e) c1 c2).symm.trans
      (Exchange.Radii.assigned_inside t.M.translates op hx k l ht hp)
  exact (key true).trans (key false).symm

lemma value_eq (k l : Bool) : (patch t j).value x k l =
    (Windows.capped (assigned t j x k l) t.L, Windows.meeting (assigned t j x k l)) := by
  unfold patch Exchange.Radii.radius Exchange.Radii.value assigned
  dsimp only
  split <;> rfl

lemma agree (hc : Windows.Comparison) (hg : t.B.Geometry)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (hx : x ∈ G)
    (hl : ∀ k l, Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l)
      (assigned t j x k l)) {l : Bool} (ha : aligned t j x l) :
    (patch t j).value x false l = (patch t j).value x true l := by
  obtain ⟨a1,f1,c1⟩ := ha.1 true
  obtain ⟨a2,f2,c2⟩ := ha.1 false
  have h := hc _ _ a1 a2 t.L (windows t.B j) cap_pos f1 f2 c1 c2 (pieces hg op hx hl ha)
    ⟨fun J => offset_of (ha.2.1 J), offset_of ha.2.2⟩
  rw [value_eq, value_eq]
  exact Prod.ext h.2.1 h.2.2

end TetrominoDeposition.Sh.Upright.Matching
