/-
Le Chen. Connect at a rounded velocity in the small cone. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SmallShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ ε G : ℝ}

def Offer (F : Shape) (v ε M G u : ℝ) (X : AxisZ) (o : ZeroOption) (a b : Layer) :=
  let h := time b - time a
  ∀ x j : ℤ, |(x:ℝ)| ≤ M → |(x:ℝ)+j| ≤ M → |(j:ℝ)| ≤ F.q*h → F.Φ h j ≤ G →
    Bridge X o v a b x j ((1+ε)*F.Φ h j + u)

/-- Costs of an offset of the integer part from the target speed. -/
lemma price_floor (f : F.Valid S V B₀) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) (j : ℤ) :
    F.Φ h ((⌊s*h⌋:ℝ)+j) ≤ h * F.Φ 1 s + F.C * (|(j:ℝ)|+1) := by
  have hi : |(⌊s*h⌋:ℝ)-s*h| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (s*h)],by linarith [Int.floor_le (s*h)]⟩
  have hj : |(⌊s*h⌋:ℝ)+j-s*h| ≤ |(j:ℝ)|+1 := by
    rw [show (⌊s*h⌋:ℝ)+j-s*h = (j:ℝ)+((⌊s*h⌋:ℝ)-s*h) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hl := f.lipschitz h h ((⌊s*h⌋:ℝ)+j) (s*h) hh hh
  rw [f.at_speed hh s, sub_self, abs_zero, zero_add] at hl
  linarith [(abs_le.mp hl).2,mul_le_mul_of_nonneg_left hj (zero_le_one.trans f.C_ge)]

lemma price_joined (f : F.Valid S V B₀) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hd : 2*F.C+1 ≤ D) {h x r : ℝ} (hr : 0 ≤ r) (hu : 1 ≤ u)
    (hx : x ≤ h * F.Φ 1 s + F.C * (r+1)) :
    (1+ε)*x + u ≤ (1+ε)*F.Φ 1 s * h + D*(r+u) := by
  have hc := zero_le_one.trans f.C_ge
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1+ε)
  have h2 := mul_le_mul_of_nonneg_right he' (mul_nonneg hc (by linarith : 0 ≤ r+1))
  have h3 := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ r+u)
  linarith [mul_le_mul_of_nonneg_left hu hc]

lemma adjust_large (f : F.Valid S V B₀)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 2*F.C+1 ≤ D)
    (hs : |s| ≤ q) (hq : 3*q ≤ F.q)
    (hh : 0 < time b - time a) (hu : 1 ≤ u) (hqu : 1 ≤ q*(time b - time a))
    (hG : (time b - time a)*F.Φ 1 s + F.C*(J+1) ≤ G)
    (offer : Offer F v ε M G u X o a b) :
    Adjust X o M J v q s ((1+ε)*F.Φ 1 s) D a b u := by
  let h := time b - time a
  change 0 < h at hh
  have huq : 1 ≤ q*h := hqu
  have hi : |(⌊s*h⌋:ℝ)-s*h| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (s*h)],by linarith [Int.floor_le (s*h)]⟩
  refine ⟨⌊s*h⌋,⌊q*h⌋,Int.floor_nonneg.mpr (zero_le_one.trans huq),hi.trans hu,
    (Int.lt_floor_add_one (q*h)).le.trans (by linarith),?_⟩
  intro j hj hj' x hx
  change |(x:ℝ)| + |s| * h + |(j:ℝ)| + u ≤ M at hx
  have hl : |(⌊s*h⌋:ℝ)| ≤ |s| * h + 1 := by
    have hb := abs_add_le ((⌊s*h⌋:ℝ)-s*h) (s*h)
    rw [sub_add_cancel,abs_mul,abs_of_pos hh] at hb
    linarith
  have hc := abs_add_le (⌊s*h⌋:ℝ) (j:ℝ)
  have hw := price_floor f hh.le s j
  apply Bridge.weaken (offer x _ ?_ ?_ ?_ ?_)
  · rw [Int.cast_add]
    exact price_joined f he he' hd (abs_nonneg _) hu hw
  · linarith [mul_nonneg (abs_nonneg s) hh.le,abs_nonneg (j:ℝ)]
  · rw [Int.cast_add]; linarith [abs_add_le (x:ℝ) ((⌊s*h⌋:ℝ)+j)]
  · rw [Int.cast_add]
    have hj'' : |(j:ℝ)| ≤ (⌊q*h⌋:ℝ) := by exact_mod_cast hj
    change _ ≤ F.q * h
    linarith [Int.floor_le (q*h),mul_le_mul_of_nonneg_right hs hh.le,
      mul_le_mul_of_nonneg_right hq hh.le]
  · rw [Int.cast_add]
    exact hw.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add_left hj' 1) (zero_le_one.trans f.C_ge))).trans hG)

end TetrominoDeposition.Shells.Variables
