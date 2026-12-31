/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PartTest
public import TetrominoDeposition.Cell.ShortGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

def rangeRadius (W e h : ℝ) := 1 + (1+2*e/h)*W

lemma radius_nonneg (hW : 0 < D) (he : 0 ≤ e) (hh : 0 < h) :
    0 ≤ rangeRadius D e h := by unfold rangeRadius; positivity

lemma piece_radius (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hs : 0 < (s:ℝ)) (hh : 0 < h) (hr : 1 ≤ R)
    (hν : supportedAt v b ν) (hfam : RangeTests v a b s h R f)
    (ht : ∀ w ∈ f, partTest n m v d ν Z w E t (t+s)) (he : 0 ≤ E)
    (hk : k ∈ weightsAt n m t (t+s) x y) (hz : inRange n m d ν Z t (t+s) x y k)
    (hp : p ∈ piecePositions n m d ν t (t+s) x y k) :
    |p-relativeSite d ν (t+s) y| ≤
      rangeRadius (width v a s b h) (pieceError v b E s x y k) h := by
  obtain ⟨u,hu,z,i,hi,j,hj,rfl,hp⟩ := hp
  have hl : ((t+s:Time):ℝ)-u ≤ (s:ℝ) := by
    rw [NNReal.coe_add]
    linarith only [show (t:ℝ) ≤ u from hu.1]
  have h₁ := he.trans (whole_piece ht hfam.own hk hz).1
  have h₂ := short_range hv hf hb hs hh hr hν hfam hl h₁
    (Y:=(z:ℝ)-y) (fun _ hw => tail_gain ht hfam.own hu hi hj hz hw)
  rw [rangeRadius,← sub_add_sub_cancel p (relativeSite d ν u z) (relativeSite d ν (t+s) y)]
  refine (abs_add_le _ _).trans (add_le_add hp ?_)
  rw [show relativeSite d ν u z-relativeSite d ν (t+s) y =
    (z:ℝ)-y-ν*(((t+s:Time):ℝ)-u) by unfold relativeSite; ring]
  exact h₂

lemma piece_loss (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hh : 0 < h)
    (hfam : RangeTests v a b s h R f)
    (ht : ∀ w ∈ f, partTest n m v d ν Z w E t (t+s))
    (hk : k ∈ weightsAt n m t (t+s) x y) (hz : inRange n m d ν Z t (t+s) x y k)
    (hR : pieceError v b E s x y k-E+2*h ≤ R^4*h) :
    tiltLoss v a s ((x:ℝ)-y) b ≤ R^4*h ∧
    piecePay b x y k ≤ (s:ℝ)*v b-tiltLoss v a s ((x:ℝ)-y) b+(E+2*h) := by
  obtain ⟨hle,hg⟩ := whole_piece ht hfam.own hk hz
  have hu := full_gain hv ha hfam hh (sub_nonneg.mpr hle) hR hg
  refine ⟨hu.trans hR,?_⟩
  unfold pieceError at hu
  linarith only [hu]

end Chord

end TetrominoDeposition.Cell
