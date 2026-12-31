/-
Le Chen. A group near one line costs at least the target of the line on its panels. Book,
Chapter 16, E:tt-group.
-/
module

public import TetrominoDeposition.Shells.Lines.OneLine
public import TetrominoDeposition.Shells.Lines.Levels

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_restrict)

variable {Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {a s v σ : ℝ} {K n : ℕ}
  {q : ℕ → ℝ × Tag}

/-- The target after j panels, as a cost: σ saved in each panel, and the offset w. -/
def target (σ w : ℝ) (K j : ℕ) : ℝ := -(σ*j)+w*(j/K)

/-- In the tube J with best rewards k near the target, the cost from the launch i through
the launch j is at least the target of the panels m i to m j, up to 2E+2L. -/
theorem group_target (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none) (hs : 0 < s)
    {J : ℕ → Set ℤ} {x₀ : ℤ} {y k : ℕ → ℤ} {w E L : ℝ}
    (best : ∀ j ≤ K, Best a s v J x₀ j (y j) (k j) Y)
    (near : ∀ j ≤ K, |v*(j*s)-k j-target σ w K j| ≤ E)
    (hy : ∀ j < K, y j ∈ J j ∧ y (j+1) ∈ J j) {m : ℕ → ℕ}
    (hm : ∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) (ho : Inside a s J K p (before (q i).1) (after (q j).1))
    (enter : ∃ r : History, r.Across Y none (before (a+m i*s)) (before (q i).1) ∧
      r.Confined none (J (m i)) ∧ r.start = y (m i) ∧ r.finish = p.site (before (q i).1) ∧
        r.cost v ≤ L)
    (leave : ∃ r : History, r.Across Y none (after (q j).1) (before (a+m j*s+s)) ∧
      r.Confined none (J (m j)) ∧ r.start = p.site (after (q j).1) ∧
        r.finish = y (m j+1) ∧ r.cost v ≤ L) :
    (-σ+w/K)*((m j:ℝ)-m i+1)-(2*E+2*L) ≤
      (p.restrict (before (q i).1) (after (q j).1)).cost v := by
  obtain ⟨hi₁,hi₂,hi₃⟩ := hm i (hij.trans hj)
  obtain ⟨hj₁,hj₂,hj₃⟩ := hm j hj
  have hqq := h.le hij hj
  have hmm : m i ≤ m j := by
    have h₁ : (m i:ℝ)*s < (m j+1)*s := by linarith
    have h₂ : (m i:ℝ) < m j+1 := lt_of_mul_lt_mul_right h₁ hs.le
    have h₃ : m i < m j+1 := by exact_mod_cast h₂
    omega
  have hle : before (q i).1 ≤ after (q j).1 :=
    (Interior.cyl_before hqq).trans (splice_before_lt_after _).le
  have hw : p.Within (before (q i).1) (after (q j).1) :=
    ⟨(h.hit i (hij.trans hj)).2.1,hle,(h.hit j hj).2.2.1⟩
  obtain ⟨hr,hr₁,hr₂⟩ := splice_restrict cut hp (.inl rfl) (.inr (.inl rfl)) hw
  have ha := ho.along cut hp (.inl rfl) (.inr (.inl rfl)) hw
  have hg := group_lower (y := y) cut hs hmm (best _ hi₁.le) (best _ hj₁)
    (fun l hl => (hy l (hl.trans_lt hj₁)).1) (fun l hl => (hy l (hl.trans_lt hj₁)).2)
    hi₃ hj₂ hr (fun l hl => ha l (hl.trans_le hj₁)) (by rwa [← hr₁] at enter)
    (by rwa [← hr₂] at leave)
  have n₁ := abs_le.mp (near _ hi₁.le)
  have n₂ := abs_le.mp (near _ hj₁)
  have ht : target σ w K (m j+1)-target σ w K (m i) = (-σ+w/K)*((m j:ℝ)-m i+1) := by
    unfold target; push_cast; ring
  linarith [n₁.1,n₁.2,n₂.1,n₂.2]

/-- The form for cheap_one_line, with all panels counted. -/
theorem part_low {m : ℕ → ℕ} {w D B : ℝ} (hw : |w| ≤ D) {i j : ℕ}
    (hm : (m j:ℝ)-m i+1 ≤ K) (hm₀ : 0 ≤ (m j:ℝ)-m i+1)
    (hg : (-σ+w/K)*((m j:ℝ)-m i+1)-B ≤
      (p.restrict (before (q i).1) (after (q j).1)).cost v) :
    -(D+B) ≤ part p v σ q m i j := by
  have hD : 0 ≤ D := (abs_nonneg w).trans hw
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hq : ((m j:ℝ)-m i+1)/K ≤ 1 := div_le_one_of_le₀ hm hK
  have hq₀ : 0 ≤ ((m j:ℝ)-m i+1)/K := div_nonneg hm₀ hK
  have h₁ : -D ≤ w*(((m j:ℝ)-m i+1)/K) := by
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hw).1 hq₀
    have h₃ := mul_le_mul_of_nonneg_left hq hD
    linarith
  have h₄ : (-σ+w/K)*((m j:ℝ)-m i+1) = -(σ*((m j:ℝ)-m i+1))+w*(((m j:ℝ)-m i+1)/K) := by ring
  unfold part
  linarith

end TetrominoDeposition.Shells.Lines
