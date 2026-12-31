/-
Le Chen. T:sh-order, I10f. Large duration and the number of prescribed sites. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Shells.Repeat.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Shells.Variables (Scales)
open Shells.Repeat (window_finite width_pos width_small height_atTop)
open Topology

lemma room (z r d : ℝ) (hr : 1 ≤ r) (hd : r < d) :
    let I := siteWindow z r
    let J := siteWindow z d
    I.Finite ∧ ∃ hJ : J.Finite, (hJ.toFinset.card:ℝ) ≤ 2*d+3 ∧
      ∃ i ∈ I, ∃ R : ℤ, i ≤ R ∧ R ∉ J ∧ Ico i R ⊆ J := by
  intro I J
  have hJ := window_finite z d
  have hd' : 0 ≤ d := by linarith
  have sub : hJ.toFinset ⊆ Finset.Icc ⌊z-d⌋ ⌊z+d⌋ := by
    intro j hj
    obtain ⟨hl,hu⟩ := abs_le.mp (show |(j:ℝ)-z| ≤ d from hJ.mem_toFinset.mp hj)
    refine Finset.mem_Icc.mpr ⟨?_,Int.le_floor.mpr (by linarith)⟩
    exact_mod_cast (Int.floor_le (z-d)).trans (by linarith : z-d ≤ (j:ℝ))
  refine ⟨window_finite z r,hJ,?_,⌊z⌋,?_,⌊z+d⌋+1,?_,?_,?_⟩
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) ?_
    have hf : ⌊z-d⌋ ≤ ⌊z+d⌋ := Int.floor_mono (by linarith)
    rw [Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (z+d),Int.lt_floor_add_one (z-d)]
  · change |(⌊z⌋:ℝ) - z| ≤ r
    rw [abs_le]
    constructor <;> linarith [Int.lt_floor_add_one z,Int.floor_le z]
  · have : ⌊z⌋ ≤ ⌊z+d⌋ := Int.floor_mono (by linarith)
    omega
  · intro h
    have hu := (abs_le.mp (show |((⌊z+d⌋+1:ℤ):ℝ)-z| ≤ d from h)).2
    push_cast at hu
    linarith [Int.lt_floor_add_one (z+d)]
  · rintro j ⟨hj,hj'⟩
    have h1 : (⌊z⌋:ℝ) ≤ j := by exact_mod_cast hj
    have h2 : (j:ℝ) ≤ ⌊z+d⌋ := by exact_mod_cast (show j ≤ ⌊z+d⌋ by omega)
    change |(j:ℝ) - z| ≤ d
    rw [abs_le]
    constructor <;> linarith [Int.lt_floor_add_one z,Int.floor_le (z+d)]

lemma sizes {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) (hv : 0 < g 0)
    {A H D : ℝ} (ha : 0 < A) (hh : 0 < H) (hd : A < D) :
    ∃ s : ℝ, S.t₀ ≤ s ∧ ∀ t : ℝ, s ≤ t → 0 < t ∧ 1 ≤ A*S.W t ∧ A*S.W t < D*S.W t ∧
      2*(D*S.W t)+3 < g 0*t-H*S.B t := by
  have hd' := ha.trans hd
  have hc : 0 < 2*D+3+H := by positivity
  obtain ⟨s,hs'⟩ := eventually_atTop.1 (((height_atTop hs).eventually_ge_atTop (1:ℝ)).and
    (((height_atTop hs).eventually_ge_atTop (1/A)).and
      ((width_small hs).eventually (gt_mem_nhds (div_pos hv hc)))))
  refine ⟨max S.t₀ s,le_max_left _ _,fun t ht => ?_⟩
  obtain ⟨hb,hA,hW⟩ := hs' t ((le_max_right _ _).trans ht)
  have ht' := hs.t₀_pos.trans_le ((le_max_left _ _).trans ht)
  have hB : S.B t ≤ S.W t := by change S.B t ≤ S.B t ^ 2; nlinarith
  have hA' := (div_le_iff₀ ha).mp hA
  have hlim := (div_lt_div_iff₀ ht' hc).mp hW
  refine ⟨ht',?_,mul_lt_mul_of_pos_right hd (width_pos hs ht'),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hB ha.le]
  · nlinarith [mul_le_mul_of_nonneg_left hB hh.le]

end TetrominoDeposition.Sh.Upright.LocalBox
