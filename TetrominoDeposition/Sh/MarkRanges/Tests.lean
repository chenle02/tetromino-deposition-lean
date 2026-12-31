/-
Le Chen. P:sh-chord A3, Chapter 20. L:power-range-tests (Chapter 14) for a convex speed with
distinct outward slopes. Adapted from Cell/PieceWidth and RangeSlopes through RangeTests, ShortGain.
-/
module

public import TetrominoDeposition.Sh.RangesTarget
public import TetrominoDeposition.Sh.SlopesScale
public import TetrominoDeposition.Cell.PartitionRangesClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {a w h X p e E b s Y ν Z L R : ℝ}

lemma enlarge_width_of_convex (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hE : 0 ≤ E) :
    width v a s w (513*(E+e)) ≤ 513*(1+E/e)*width v a s w e := by
  let F := 513*(1+E/e)
  have hd := div_nonneg hE he.le
  have hp : 1 ≤ F := by unfold F; linarith
  have hi : F*e = 513*(E+e) := by unfold F; field_simp; ring
  have hu := Slope.width_scale hv hw hs he (zero_lt_one.trans_le hp)
  rw [hi] at hu
  exact (Slope.width_mono hv hw hs (by positivity) (le_mul_of_one_le_left hs.le hp)
    le_rfl).trans_eq hu

lemma own_slope_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hR : 1 ≤ R) :
    rangeSlope v a b L h R b := by
  have h₁ : 1 ≤ R^5 := one_le_pow₀ hR
  have hw := (div_pos hh ((abs_nonneg b).trans_lt hb)).le.trans (Slope.width_lower hv hb hL hh)
  exact ⟨hb,le_mul_of_one_le_left (edge_pos hb).le h₁,le_mul_of_one_le_left hw h₁⟩

lemma widen_four_of_convex (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hL : 0 < L) (hh : 0 < h) :
    width v a L w h ≤ 4 * width v a L w (h/4) := by
  have hi := Slope.width_scale hv hw hL (by positivity : 0 < h/4) (by norm_num : (0:ℝ) < 4)
  rw [show 4*(h/4) = h by ring] at hi
  exact (Slope.width_mono hv hw hL hh (by linarith : L ≤ 4*L) le_rfl).trans_eq hi

lemma range_midpoint_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hp : 1 ≤ p) (hp' : p ≤ R^4) (hx : X ∈ allowed v a L b (p*h)) :
    let w := centreTest v a L X (h/4)
    rangeSlope v a b L h R w ∧ tiltLoss v a L X w ≤ h/4 := by
  intro w
  have ha := (abs_nonneg b).trans_lt hb
  have hp₀ := zero_lt_one.trans_le hp
  have h₀ : 0 < h/4 := by positivity
  let J := nearSlopes v a L X (h/4)
  have hl : sInf J < sSup J := sub_pos.mp (level_length hv ha hL h₀ X)
  have hw : w = (sInf J+sSup J)/2 := rfl
  have hm : w ∈ J := by
    rw [show J = Icc (sInf J) (sSup J) from near_interval hv ha hL h₀ X]
    exact ⟨by linarith,by linarith⟩
  have hi := middle_comparison hv ha hL h₀ hb (mul_pos hp₀ hh).le hx w
    ⟨by change sInf J + (sSup J - sInf J)/4 ≤ w; linarith only [hl,hw],
     by change w ≤ sSup J - (sSup J - sInf J)/4; linarith only [hl,hw]⟩
  have he : edgeDist a b ≤ 20*(1+p)*edgeDist a w := by
    refine (mul_le_mul_iff_left₀ hh).mp ?_
    have hn : 0 ≤ edgeDist a w :=
      le_min zero_le_one (sub_nonneg.mpr (abs_le.mpr hm.1))
    linarith only [hi.1,mul_nonneg hn hh.le]
  have he' : 0 < edgeDist a w := pos_of_mul_pos_right
    ((edge_pos hb).trans_le he) (by positivity)
  have hw' := sub_pos.mp (he'.trans_le (min_le_right _ _))
  have hb' := range_multiple hr hp'
  refine ⟨⟨hw',he.trans (mul_le_mul_of_nonneg_right (by linarith) he'.le),?_⟩,
    sub_le_iff_le_add'.mpr hm.2⟩
  obtain ⟨h₁,h₂⟩ := Slope.allowed_endpoints hv hw' hL h₀
  have h₃ := Slope.width_pair hv hb hL (by positivity : 0 < 9*(p*h+h/4))
    (hi.2 h₁.1) (hi.2 h₂.1)
  have h₄ : 9*(p*h+h/4) ≤ 513*(p*h+h) := by
    linarith only [hh,mul_pos hp₀ hh]
  have h₅ := Slope.width_mono hv hb hL (by positivity) le_rfl h₄
  have h₆ := enlarge_width_of_convex hv hb hL hh (mul_pos hp₀ hh).le
  rw [mul_div_cancel_right₀ _ hh.ne'] at h₆
  have h₇ := (div_pos hh ha).le.trans (Slope.width_lower hv hb hL hh)
  have h₈ : width v a L w (h/4) ≤ 513*(1+p)*width v a L b h :=
    h₃.trans (h₅.trans h₆)
  linarith only [widen_four_of_convex hv hw' hL hh,h₈,mul_le_mul_of_nonneg_right hb' h₇]

lemma boundary_gain_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hp : 1 ≤ p) (hp' : p ≤ R^4)
    (hx : IsLeast (allowed v a L b (p*h)) X ∨ IsGreatest (allowed v a L b (p*h)) X) :
    let w := centreTest v a L X (h/4)
    rangeSlope v a b L h R w ∧ p*h-h/4 ≤ tiltGain v b w L X := by
  intro w
  obtain ⟨hw,hi⟩ := range_midpoint_of_convex hv hb hL hh hr hp hp' (hx.elim And.left And.left)
  have ht := boundary_loss hv hb hx
  refine ⟨hw,?_⟩
  change tiltLoss v a L X w ≤ h/4 at hi
  unfold tiltLoss objective at hi ht
  unfold tiltGain
  linarith only [hi,ht]

lemma level_pair_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hs : supportedAt v b ν) (hp : 1 ≤ p) (hp' : p ≤ R^4) :
    let F := levelPair v a b L h p
    (∀ w ∈ F, rangeSlope v a b L h R w) ∧
    ∀ Y, (∀ w ∈ F, tiltGain v b w L Y < p*h-h/4) → Y ∈ allowed v a L b (p*h) := by
  intro F
  have he := mul_pos (zero_lt_one.trans_le hp) hh
  obtain ⟨hl,hu⟩ := Slope.allowed_endpoints hv hb hL he
  have h₁ := boundary_gain_of_convex hv hb hL hh hr hp hp' (.inl hl)
  have h₂ := boundary_gain_of_convex hv hb hL hh hr hp hp' (.inr hu)
  have h₃ : 0 < p*h-h/4 := by linarith only [hh,le_mul_of_one_le_left hh.le hp]
  constructor
  · intro w hw
    simp only [F,levelPair,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact h₁.1
    exact h₂.1
  intro Y hy
  have hm := supported_mem hs hL.le he.le a
  rw [Slope.allowed_interval hv hb hL he]
  constructor
  · by_contra! h
    have hi := gain_outside hs hL.le (h₃.trans_le h₁.2) (.inl ⟨h.le,hl.2 hm⟩)
    exact (not_lt.mpr (h₁.2.trans hi)) (hy _ (by simp [F,levelPair]))
  by_contra! h
  have hi := gain_outside hs hL.le (h₃.trans_le h₂.2) (.inr ⟨hu.2 hm,h.le⟩)
  exact (not_lt.mpr (h₂.2.trans hi)) (hy _ (by simp [F,levelPair]))

/-- Test the original tilt and the two endpoint witnesses at each integer level. -/
lemma range_tests_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 10000 ≤ R)
    (hs : supportedAt v b ν) :
    ∃ F, RangeTests v a b L h R F := by
  let J := Finset.range ⌊R^4⌋₊
  let G := fun i : ℕ => levelPair v a b L h (i+1:ℕ)
  have hr' : 1 ≤ R := by linarith
  have h₀ : 1 ≤ R^4 := one_le_pow₀ hr'
  refine ⟨insert b (J.biUnion G),Finset.mem_insert_self _ _,?_,?_,?_⟩
  · have ht : (J.card:ℝ) ≤ R^4 := by
      simpa [J] using Nat.floor_le (zero_le_one.trans h₀)
    have hi := (Finset.card_insert_le b (J.biUnion G)).trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul J G 2 (fun i _ =>
        (Finset.card_insert_le _ _).trans (by simp))) _)
    have h₁ : ((insert b (J.biUnion G)).card:ℝ) ≤ J.card*2+1 := by exact_mod_cast hi
    linarith
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact own_slope_of_convex hv hb hL hh hr'
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hw
    have hu : i+1 ≤ ⌊R^4⌋₊ := Finset.mem_range.mp hi
    have h₁ : ((i+1:ℕ):ℝ) ≤ R^4 :=
      (Nat.cast_le.mpr hu).trans (Nat.floor_le (zero_le_one.trans h₀))
    exact (level_pair_of_convex hv hb hL hh hr hs (by simp) h₁).1 w hi'
  rintro (_|i) hk hi Y hy
  · omega
  have hj : i ∈ J := Finset.mem_range.mpr (Nat.le_floor hi)
  exact (level_pair_of_convex hv hb hL hh hr hs (by simp) hi).2 Y fun w hw =>
    hy w (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,hj,hw⟩))

variable {F : Finset ℝ}

lemma short_range_of_convex (hv : ConvexOn ℝ univ v)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 1 ≤ R)
    (hs : supportedAt v b ν) (ht : RangeTests v a b L h R F) (hZ : Z ≤ L) (he : 0 ≤ e)
    (hg : ∀ w ∈ F, tiltGain v b w Z Y ≤ e) :
    |Y-ν*Z| ≤ (1+2*e/h)*width v a L b h := by
  have h₁ := ht.detect 1 le_rfl (by simpa using (one_le_pow₀ hr : 1 ≤ R^4))
    (ν*L+(Y-ν*Z)/(1+2*e/h))
  rw [Nat.cast_one] at h₁
  have h₂ := h₁ fun w hw => short_gain hs hL.le hZ he hh (hg w hw)
  rw [one_mul] at h₂
  have hm := supported_mem hs hL.le hh.le a
  have hi := Slope.width_pair hv hb hL hh hm h₂
  have hj := Slope.width_pair hv hb hL hh h₂ hm
  rw [mul_comm (1+2*e/h),← div_le_iff₀ (by positivity : 0 < 1+2*e/h),
    ← show |(Y-ν*Z)/(1+2*e/h)| = |Y-ν*Z|/(1+2*e/h) by
      rw [abs_div,abs_of_pos (by positivity : 0 < 1+2*e/h)]]
  exact abs_le.mpr ⟨by linarith only [hj],by linarith only [hi]⟩

end TetrominoDeposition.Sh.Link.MarkRanges
