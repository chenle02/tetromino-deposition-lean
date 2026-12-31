/-
Le Chen. The grid of centres. In each panel a line has the nearest multiple of W_s as the
centre of its box. The number of centres depends on K only. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Tubes
public import TetrominoDeposition.Shells.Lines.Count

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {r s d t g D : ℝ} {l : Datum} {m : ℕ}

theorem width_ratio (hS : S.Physical v) (hs : S.t₀ ≤ s) (hr : s ≤ r) (ht : s = r*t) :
    S.W r*t ≤ S.W s := by
  have hs₀ := hS.t₀_pos.trans_le hs
  have hr₀ := hs₀.trans_le hr
  have hB := hS.pos s hs₀
  have h := (hS.ratios _ _ hs hr).2.2
  have h₁ := pow_le_pow_left₀ (div_nonneg (hS.pos r hr₀).le hB.le) h 2
  rw [Real.sq_sqrt (div_nonneg hr₀.le hs₀.le),div_pow,div_le_div_iff₀ (by positivity) hs₀] at h₁
  have h₂ : S.B r^2*(r*t) ≤ r*S.B s^2 := by rwa [← ht]
  change S.B r^2*t ≤ S.B s^2
  exact le_of_mul_le_mul_left (by linarith) hr₀

/-- The width of a panel is small against that of the strip, after K. -/
theorem width_small (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → C*S.W (d*r/K) ≤ e*S.W r := by
  filter_upwards [panel_small hS hd hd' 0 (|C|+1) (lt_min he one_pos)] with K hK
  refine ⟨hK.1,fun r hr => ?_⟩
  have h := hK.2 r hr
  rw [pow_zero,mul_one] at h
  have hB := (hS.pos _ (hS.t₀_pos.trans_le hr)).le
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow] at h₁
  have hW : 0 ≤ S.W (d*r/K) := sq_nonneg _
  have hW' : 0 ≤ S.W r := sq_nonneg _
  have h₂ : C ≤ (|C|+1)^2 := by nlinarith [le_abs_self C,abs_nonneg C]
  have h₃ : min e 1^2 ≤ e := by
    have h₄ := min_le_left e 1
    have h₅ := min_le_right e 1
    have h₆ : 0 < min e 1 := lt_min he one_pos
    nlinarith
  exact (mul_le_mul_of_nonneg_right h₂ hW).trans (h₁.trans (mul_le_mul_of_nonneg_right h₃ hW'))

/-- The number of the centre for the line l in the panel m, in units W_s. -/
def slot (S : Scales) (r s d t : ℝ) (l : Datum) (m : ℕ) : ℤ :=
  round (S.W r*l.at d (m*t)/S.W s)

theorem slot_near (hW : 0 < S.W s) :
    |S.W r*l.at d (m*t)-S.W s*slot S r s d t l m| ≤ S.W s/2 := by
  have h := abs_sub_round (S.W r*l.at d (m*t)/S.W s)
  have he : S.W r*l.at d (m*t)-S.W s*slot S r s d t l m =
      S.W s*(S.W r*l.at d (m*t)/S.W s-round (S.W r*l.at d (m*t)/S.W s)) := by
    unfold slot; field_simp
  rw [he,abs_mul,abs_of_pos hW]
  linarith [mul_le_mul_of_nonneg_left h hW.le]

/-- Finitely many centres, with a bound in t = d/K only. -/
theorem slot_count (hW : 0 < S.W s) (hWr : 0 ≤ S.W r) (ht : 0 < t) (hWt : S.W r*t ≤ S.W s)
    (hl : |l.at d (m*t)| ≤ D) : |(slot S r s d t l m:ℝ)| ≤ D/t+1 := by
  have hD := (abs_nonneg _).trans hl
  have h := abs_sub_round (S.W r*l.at d (m*t)/S.W s)
  have h₁ : |S.W r*l.at d (m*t)/S.W s| ≤ D/t := by
    rw [abs_div,abs_mul,abs_of_pos hW,abs_of_nonneg hWr,div_le_div_iff₀ hW ht]
    calc S.W r*|l.at d (m*t)| * t = S.W r*t*|l.at d (m*t)| := by ring
      _ ≤ S.W s*D := mul_le_mul hWt hl (abs_nonneg _) hW.le
      _ = D*S.W s := mul_comm _ _
  have h₂ := abs_sub_le (slot S r s d t l m:ℝ) (S.W r*l.at d (m*t)/S.W s) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h₂
  change |S.W r*l.at d (m*t)/S.W s-slot S r s d t l m| ≤ 1/2 at h
  linarith

/-- The rounded sites of the line in this panel are in the box. -/
theorem slot_site (hW : 1 ≤ S.W s) (hWr : 0 ≤ S.W r) (hWt : S.W r*t ≤ S.W s) (hd : 0 < d)
    (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D) {u : ℝ} (h₀ : m*t ≤ u) (h₁ : u ≤ m*t+t) :
    |(round (S.W r*l.at d u):ℝ)-S.W s*slot S r s d t l m| ≤ (D+1)*S.W s := by
  have a₁ := abs_sub_round (S.W r*l.at d u)
  rw [abs_sub_comm] at a₁
  have a₂ := slot_near (S := S) (r := r) (d := d) (t := t) (l := l) (m := m) (zero_lt_one.trans_le hW)
  have a₃ : |S.W r*l.at d u-S.W r*l.at d (m*t)| ≤ D*S.W s := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hWr]
    have h := at_move hd hz u (m*t)
    have h₂ : |u-m*t| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
    calc S.W r*|l.at d u-l.at d (m*t)| ≤ S.W r*(D*t) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h₂ hD)) hWr
      _ = D*(S.W r*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWt hD
  have a₄ := abs_sub_le (round (S.W r*l.at d u):ℝ) (S.W r*l.at d u) (S.W s*slot S r s d t l m)
  have a₅ := abs_sub_le (S.W r*l.at d u) (S.W r*l.at d (m*t)) (S.W s*slot S r s d t l m)
  linarith

/-- The tube is inside a window about the centre. -/
theorem slot_tube (hW : 0 < S.W s) (ht : 0 < t) (hWt : S.W r*t ≤ S.W s) (hg : 0 ≤ g) :
    tube (S.W r) g d t l m ⊆ siteWindow (S.W s*slot S r s d t l m) ((g/t+1)*S.W s) := by
  intro i hi
  have h₁ : |(i:ℝ)-S.W r*l.at d (m*t)| ≤ g*S.W r := hi
  have h₂ := slot_near (S := S) (r := r) (d := d) (t := t) (l := l) (m := m) hW
  have h₃ : g*S.W r ≤ g/t*S.W s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left hWt hg
  exact (abs_sub_le (i:ℝ) (S.W r*l.at d (m*t)) _).trans (by linarith)

/-- A neighbourhood of the box is inside the tube. -/
theorem slot_inner (hW : 0 < S.W s) {D' ρ : ℝ} (hg : (D'+ρ+1)*S.W s ≤ g*S.W r) {x : ℝ}
    (hx : |x-S.W s*slot S r s d t l m| ≤ D'*S.W s) :
    siteWindow x (ρ*S.W s) ⊆ tube (S.W r) g d t l m := by
  intro i hi
  have h₁ : |(i:ℝ)-x| ≤ ρ*S.W s := hi
  have h₂ := slot_near (S := S) (r := r) (d := d) (t := t) (l := l) (m := m) hW
  rw [abs_sub_comm] at h₂
  have h₃ := abs_sub_le (i:ℝ) x (S.W r*l.at d (m*t))
  have h₄ := abs_sub_le x (S.W s*slot S r s d t l m) (S.W r*l.at d (m*t))
  change |(i:ℝ)-S.W r*l.at d (m*t)| ≤ g*S.W r
  linarith

/-- The tube of one line does not meet the boxes of the other. -/
theorem slot_apart {k : ℕ} {δ : ℝ} {f : Fin k → Datum} (hW : 1 ≤ S.W s) (hWr : 0 < S.W r)
    (hg' : 2*g < δ) (hd : 0 < d) (hf : Allowed D δ d f) {i j : Fin k} (hm : (m:ℝ)*t ∈ Icc 0 d)
    {D' : ℝ} (hg : (D'+1+1)*S.W s ≤ g*S.W r) {x y : ℤ} (hx : x ∈ tube (S.W r) g d t (f i) m)
    (hxy : |(x:ℝ)-y| ≤ 1) (hy : |(y:ℝ)-S.W s*slot S r s d t (f j) m| ≤ D'*S.W s) : i = j := by
  by_contra hij
  refine Set.disjoint_left.mp (tube_disjoint hWr hg' hd hf hij hm) hx
    (slot_inner (zero_lt_one.trans_le hW) hg hy ?_)
  change |(x:ℝ)-y| ≤ 1*S.W s
  linarith

end TetrominoDeposition.Shells.Lines
