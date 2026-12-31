/-
Le Chen. P:sh-chord A3, Chapter 20. Piece pay is evaluated at the absolute tilt o + w. Only
the difference of two tilts occurs in the gain, so it is computed for the centred speed.
Adapted from Cell/PartTest and PieceRadius.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

lemma whole_piece_centred (ht : ∀ w ∈ f, partTest n m v d ν Z (o+w) E t (t+s))
    (hb : b ∈ f) (hk : k ∈ weightsAt n m t (t+s) x y)
    (hz : inRange n m d ν Z t (t+s) x y k) :
    E ≤ pieceError v (o+b) E s x y k ∧
      ∀ w ∈ f, tiltGain (centred v o) b w s ((x:ℝ)-y) ≤ pieceError v (o+b) E s x y k-E := by
  have hi (w) (hw : w ∈ f) := ht w hw _ _ le_rfl le_self_add le_rfl x y k hk hz
  simp only [NNReal.coe_add,add_sub_cancel_left] at hi
  constructor
  · unfold pieceError
    linarith only [hi b hb]
  intro w hw
  unfold pieceError tiltGain centred piecePay
  unfold piecePay at hi
  linarith only [hi w hw]

lemma tail_gain_centred (ht : ∀ w ∈ f, partTest n m v d ν Z (o+w) E t (t+s))
    (hb : b ∈ f) (hu : u ∈ Icc t (t+s))
    (hi : i ∈ weightsAt n m t u x z) (hj : j ∈ weightsAt n m u (t+s) z y)
    (hz : inRange n m d ν Z t (t+s) x y (i+j)) (hw : w ∈ f) :
    tiltGain (centred v o) b w (((t+s:Time):ℝ)-u) ((z:ℝ)-y) ≤ pieceError v (o+b) E s x y (i+j) := by
  obtain ⟨h₁,h₂⟩ := range_parts hu.1 hu.2 hi hj hz
  have h₃ := ht b hb _ _ le_rfl hu.1 hu.2 _ _ _ hi h₁
  have h₄ := ht w hw _ _ hu.1 hu.2 le_rfl _ _ _ hj h₂
  rw [pieceError,pay_add (o+b) x z]
  unfold piecePay at h₃ h₄ ⊢
  unfold tiltGain centred
  rw [NNReal.coe_add] at h₄ ⊢
  linarith only [h₃,h₄]

lemma piece_radius_centred (hv : ConvexOn ℝ univ (centred v o))
    (hb : |b| < a) (hs : 0 < (s:ℝ)) (hh : 0 < h) (hr : 1 ≤ R)
    (hν : supportedAt (centred v o) b ν) (hfam : RangeTests (centred v o) a b s h R f)
    (ht : ∀ w ∈ f, partTest n m v d ν Z (o+w) E t (t+s)) (he : 0 ≤ E)
    (hk : k ∈ weightsAt n m t (t+s) x y) (hz : inRange n m d ν Z t (t+s) x y k)
    (hp : p ∈ piecePositions n m d ν t (t+s) x y k) :
    |p-relativeSite d ν (t+s) y| ≤
      rangeRadius (width (centred v o) a s b h) (pieceError v (o+b) E s x y k) h := by
  obtain ⟨u,hu,z,i,hi,j,hj,rfl,hp⟩ := hp
  have hl : ((t+s:Time):ℝ)-u ≤ (s:ℝ) := by
    rw [NNReal.coe_add]
    linarith only [show (t:ℝ) ≤ u from hu.1]
  have h₁ := he.trans (whole_piece_centred ht hfam.own hk hz).1
  have h₂ := short_range_of_convex hv hb hs hh hr hν hfam hl h₁
    (Y:=(z:ℝ)-y) (fun _ hw => tail_gain_centred ht hfam.own hu hi hj hz hw)
  rw [rangeRadius,← sub_add_sub_cancel p (relativeSite d ν u z) (relativeSite d ν (t+s) y)]
  refine (abs_add_le _ _).trans (add_le_add hp ?_)
  rw [show relativeSite d ν u z-relativeSite d ν (t+s) y =
    (z:ℝ)-y-ν*(((t+s:Time):ℝ)-u) by unfold relativeSite; ring]
  exact h₂

lemma piece_loss_centred (hv : ConvexOn ℝ univ (centred v o)) (ha : 0 < a) (hh : 0 < h)
    (hfam : RangeTests (centred v o) a b s h R f)
    (ht : ∀ w ∈ f, partTest n m v d ν Z (o+w) E t (t+s))
    (hk : k ∈ weightsAt n m t (t+s) x y) (hz : inRange n m d ν Z t (t+s) x y k)
    (hR : pieceError v (o+b) E s x y k-E+2*h ≤ R^4*h) :
    tiltLoss (centred v o) a s ((x:ℝ)-y) b ≤ R^4*h ∧
    piecePay (o+b) x y k ≤ (s:ℝ)*v (o+b)-tiltLoss (centred v o) a s ((x:ℝ)-y) b+(E+2*h) := by
  obtain ⟨hle,hg⟩ := whole_piece_centred ht hfam.own hk hz
  have hu := full_gain hv ha hfam hh (sub_nonneg.mpr hle) hR hg
  refine ⟨hu.trans hR,?_⟩
  unfold pieceError at hu
  linarith only [hu]

end TetrominoDeposition.Sh.Link.MarkRanges
