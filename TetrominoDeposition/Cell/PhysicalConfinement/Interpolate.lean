/-
Le Chen. Interpolate the mesh bounds at either face of every real cut. Book, Chapter 16
(E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Motion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {n : Counts} {a : Bits} {w s t : Time} {z v b γ c A L ζ : ℝ}
  {x y q : ℤ} {cs : List ℤ} {m : ℕ}

lemma line_shift {l j : ℝ} (hm : 0 < (m:ℝ)) (hs : 0 < (s:ℝ))
    (ht : (t:ℝ) = m * (s:ℝ)) (hz : 1 / (m:ℝ) ≤ ζ)
    (hl : j*s ≤ l) (hu : l ≤ j*s + s) :
    |l*b^2/(t:ℝ) - j*(b^2/m)| ≤ ζ*b^2 := by
  have he : l*b^2/(t:ℝ) - j*(b^2/m) = (l-j*s)*b^2 / ((m:ℝ)*s) := by
    rw [ht]
    field_simp
  rw [he,abs_of_nonneg (by have := sub_nonneg.mpr hl; positivity)]
  calc
    _ ≤ (s:ℝ) * b^2 / ((m:ℝ)*s) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b))
        (by positivity)
    _ = (1 / (m:ℝ))*b^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg b)

/-- Ordinary positions at the right endpoints of the pieces are enough.
The other cut is arbitrary, including the opposite face of this endpoint. -/
lemma interpolate (hm : 1 ≤ m) (hs : 1 ≤ (s:ℝ)) (ht : (t:ℝ) = m * (s:ℝ))
    (hb : 0 < b) (hg : 0 < γ) (hc : 0 < c) (hL : 0 < L) (hA : 0 < A)
    (hz : 1 / (m:ℝ) ≤ ζ) (hsmall : ((A + L)/c)*(2 / (m:ℝ)) ^ γ ≤ ζ)
    (h : Control n a w t z v b γ c A)
    (hr : Route n (marks a) w y (Ioc w (w+t)) cs x q) (hy : |(y:ℝ)-z| ≤ b^2)
    (hu : -L ≤ ((q:ℝ)-(t:ℝ)*v)/b)
    {p : ℕ → ℤ}
    (hp : ∀ j ≤ m, modOrdCut n (marks a) w (w+t) cs x y q (gridTime w s j) (p j))
    (he : ∀ j ≤ m, |(p j:ℝ) - z - ((m:ℝ)-j)*(b^2/m)| ≤ 2*ζ*b^2) :
    inPhysicalStrip n (marks a) w t z b ζ cs x y q := by
  intro r e u hrt hpos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨i,hi,hl,hr'⟩ := grid_interval (s := s) (r := r) (w := w) hm
    (by rwa [grid_end w ht])
  have ha : modBackAge w t (gridTime w s (i+1)) ≤ modBackAge w t r := by
    exact sub_le_sub_left (by exact_mod_cast hr') _
  have hd : modBackAge w t r ≤ modBackAge w t (gridTime w s (i+1)) + s := by
    have hi' : (gridTime w s i:ℝ) ≤ r := by exact_mod_cast hl
    unfold modBackAge
    rw [gridTime_succ]
    push_cast
    linarith
  have hmot := (h x y q cs hr hy).2 _ _ false e _ _ (grid_between w ht hi) hrt ha
    (hp (i+1) hi) hpos
  obtain ⟨h₁,h₂⟩ := time_fraction hm' hs ht ha hd
  have h₃ := motion hc hg hb hL hA hu h₁ h₂ hsmall hmot
  rw [grid_age ht] at ha hd
  have h₄ := line_shift (b := b) hm' (zero_lt_one.trans_le hs) ht hz ha hd
  obtain ⟨h₅,h₆⟩ := abs_le.mp (he (i+1) hi)
  obtain ⟨h₇,h₈⟩ := abs_le.mp h₃
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp h₄
  apply abs_le.mpr
  constructor <;> linarith only [h₅,h₆,h₇,h₈,h₉,h₁₀]

end TetrominoDeposition.Cell.PhysicalConfinement
