/-
Le Chen. The tubes about the lines. In each panel the tube is the set of sites close to
the line at the start of the panel. Tubes of separated lines are disjoint, and a box about a
grid centre near the line lies in the tube. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LinesTarget
public import TetrominoDeposition.Shells.Lines.Dear

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

variable {D δ d : ℝ} {k : ℕ} {l : Fin k → Datum}

/-- The line moves by at most D times the scaled time. -/
theorem at_move (hd : 0 < d) {z : Datum} (hz : |z.2.1-z.1| ≤ D*d) (u u' : ℝ) :
    |z.at d u-z.at d u'| ≤ D*|u-u'| := by
  have h : z.at d u-z.at d u' = (z.2.1-z.1)*((u-u')/d) := by unfold Datum.at; ring
  rw [h,abs_mul,abs_div,abs_of_pos hd]
  calc |z.2.1-z.1| * (|u-u'|/d) ≤ D*d*(|u-u'|/d) := by gcongr
    _ = D*|u-u'| := by field_simp

theorem at_bound (hd : 0 < d) {z : Datum} (h₀ : |z.1| ≤ D) (h₁ : |z.2.1| ≤ D) {u : ℝ}
    (hu : u ∈ Icc 0 d) : |z.at d u| ≤ D := by
  have hq₀ : 0 ≤ u/d := div_nonneg hu.1 hd.le
  have hq₁ : u/d ≤ 1 := (div_le_one hd).mpr hu.2
  have h : z.at d u = (1-u/d)*z.1+u/d*z.2.1 := by unfold Datum.at; ring
  rw [h]
  obtain ⟨a₀,a₁⟩ := abs_le.mp h₀
  obtain ⟨b₀,b₁⟩ := abs_le.mp h₁
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- Separated at both faces, the lines are separated at all times between. -/
theorem at_separated (hd : 0 < d) (h : Allowed D δ d l) {i j : Fin k} (hij : i < j) {u : ℝ}
    (hu : u ∈ Icc 0 d) : (l i).at d u+δ ≤ (l j).at d u := by
  obtain ⟨h₀,h₁⟩ := h.2 i j hij
  have hq₀ : 0 ≤ u/d := div_nonneg hu.1 hd.le
  have hq₁ : u/d ≤ 1 := (div_le_one hd).mpr hu.2
  have e (z : Datum) : z.at d u = (1-u/d)*z.1+u/d*z.2.1 := by unfold Datum.at; ring
  rw [e,e]
  nlinarith

/-- The sites within g of the line at the start of the panel m of scaled length t, in
units w. -/
def tube (w g d t : ℝ) (z : Datum) (m : ℕ) : Set ℤ := {i | |(i:ℝ)-w*z.at d (m*t)| ≤ g*w}

theorem tube_disjoint {w g t : ℝ} (hw : 0 < w) (hg : 2*g < δ) (hd : 0 < d)
    (h : Allowed D δ d l) {i j : Fin k} (hij : i ≠ j) {m : ℕ} (hm : (m:ℝ)*t ∈ Icc 0 d) :
    Disjoint (tube w g d t (l i) m) (tube w g d t (l j) m) := by
  have key {i j : Fin k} (hij : i < j) :
      Disjoint (tube w g d t (l i) m) (tube w g d t (l j) m) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hs := mul_le_mul_of_nonneg_left (at_separated hd h hij hm) hw.le
    have h₁ := (abs_le.mp (show |(x:ℝ)-w*(l i).at d (m*t)| ≤ g*w from hx)).2
    have h₂ := (abs_le.mp (show |(x:ℝ)-w*(l j).at d (m*t)| ≤ g*w from hy)).1
    have h₃ := mul_lt_mul_of_pos_right hg hw
    linarith
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact key hij
  · exact (key hij).symm

/-- Every site within ρ of a centre z' that is within κ of the line is in the tube. -/
theorem box_tube {w g t ρ κ c : ℝ} {z : Datum} {m : ℕ} (hc : |c-w*z.at d (m*t)| ≤ κ)
    (h : ρ+κ ≤ g*w) : siteWindow c ρ ⊆ tube w g d t z m := by
  intro i hi
  have h₁ : |(i:ℝ)-c| ≤ ρ := hi
  exact (abs_sub_le (i:ℝ) c _).trans (by linarith)

/-- In its panel the tube stays near the line, at each time of the panel. -/
theorem tube_near {w g t u : ℝ} (hw : 0 < w) (hd : 0 < d) {z : Datum}
    (hz : |z.2.1-z.1| ≤ D*d) (hD : 0 ≤ D) {m : ℕ} (h₀ : m*t ≤ u) (h₁ : u ≤ m*t+t) {i : ℤ}
    (hi : i ∈ tube w g d t z m) : |(i:ℝ)/w-z.at d u| ≤ g+D*t := by
  have h₂ : |(i:ℝ)/w-z.at d (m*t)| ≤ g := by
    have he : (i:ℝ)/w-z.at d (m*t) = ((i:ℝ)-w*z.at d (m*t))/w := by field_simp
    rw [he,abs_div,abs_of_pos hw,div_le_iff₀ hw]
    exact hi
  have h₃ := at_move hd hz (m*t) u
  have h₄ : |m*t-u| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₅ := mul_le_mul_of_nonneg_left h₄ hD
  have h₆ := abs_sub_le ((i:ℝ)/w) (z.at d (m*t)) (z.at d u)
  linarith

/-- A site outside the tube is far from the line, at each time of the panel. -/
theorem off_tube {w g t u : ℝ} (hw : 0 < w) (hd : 0 < d) {z : Datum}
    (hz : |z.2.1-z.1| ≤ D*d) (hD : 0 ≤ D) {m : ℕ} (h₀ : m*t ≤ u) (h₁ : u ≤ m*t+t) {i : ℤ}
    (hi : i ∉ tube w g d t z m) : g-D*t ≤ |(i:ℝ)/w-z.at d u| := by
  have h₂ : g < |(i:ℝ)/w-z.at d (m*t)| := by
    have he : (i:ℝ)/w-z.at d (m*t) = ((i:ℝ)-w*z.at d (m*t))/w := by field_simp
    rw [he,abs_div,abs_of_pos hw,lt_div_iff₀ hw]
    exact not_le.mp hi
  have h₃ := at_move hd hz u (m*t)
  have h₄ : |u-m*t| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₅ := mul_le_mul_of_nonneg_left h₄ hD
  have h₆ := abs_sub_le ((i:ℝ)/w) (z.at d u) (z.at d (m*t))
  linarith

end TetrominoDeposition.Shells.Lines
