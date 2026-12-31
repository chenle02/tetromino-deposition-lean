/-
Le Chen. The holes of two radii of the list are nested, since the scale
increases with the age. Book, Chapter 19. After `Exchange/Radii/Shell` and
`Exchange/Radii/Guard`.
-/
module

public import TetrominoDeposition.Mix.Realize.Units
public import TetrominoDeposition.Exchange.Radii.Shell
import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Exchange.Match (hole)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The scale does not decrease, since the gain of the speed is convex. -/
lemma scale_mono {r t A B : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ha : IsScale X r A)
    (hb : IsScale X t B) : A ≤ B := by
  by_contra! h
  have hB : 0 < B := one_pos.trans_le hb.1
  have hA : 0 < A := hB.trans h
  have hc := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ (1/B))
    (show 0 ≤ 1 - B/A from sub_nonneg.2 ((div_le_one hA).2 h.le))
    (show 0 ≤ B/A by positivity) (by ring)
  have e : (1 - B/A) • (0:ℝ) + (B/A) • (1/B) = 1/A := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  let gA := X.speed (1/A) - X.speed 0
  let gB := X.speed (1/B) - X.speed 0
  have h1 : gA ≤ B/A * gB := by simp only [gA, gB]; linarith
  have h2 : r * gA = A := ha.2
  have h3 : t * gB = B := hb.2
  have h4 : 0 < gA := by
    by_contra! hn
    nlinarith
  have h5 : A ≤ B/A * B := calc
    A = r * gA := h2.symm
    _ ≤ t * gA := mul_le_mul_of_nonneg_right hrt h4.le
    _ ≤ t * (B/A * gB) := mul_le_mul_of_nonneg_left h1 (hr.le.trans hrt)
    _ = B/A * B := by rw [← h3]; ring
  have h6 : B/A * B < 1 * B := mul_lt_mul_of_pos_right ((div_lt_one hA).2 h) hB
  linarith

variable {A : ℝ → ℝ} {t₀ D : ℝ}

lemma width_nonneg (r : ℝ) : 0 ≤ (ageScales X A).W r := sq_nonneg _

lemma width_radius (j : ℕ) :
    (ageScales X A).W (ageRadius X j) = A (Shells.Variables.radius j) ^ 2 := ageScales_W A _

lemma width_mono (hA : ScaleFrom X t₀ A) {i j : ℕ} (h0 : t₀ ≤ Shells.Variables.radius j)
    (h : j ≤ i) : (ageScales X A).W (ageRadius X j) ≤ (ageScales X A).W (ageRadius X i) := by
  have h1 : Shells.Variables.radius j ≤ Shells.Variables.radius i :=
    pow_le_pow_right₀ (by norm_num) h
  rw [width_radius, width_radius]
  exact pow_le_pow_left₀ (zero_le_one.trans (hA _ h0).1)
    (scale_mono (by unfold Shells.Variables.radius; positivity) h1 (hA _ h0) (hA _ (h0.trans h1))) 2

/-- The hole of time radius a 2^j/α lies in the hole of time radius h 2^i/α, for a level i that is
b steps larger, once a ≤ h 2^b. -/
theorem holes_nested (hA : ScaleFrom X t₀ A) (hD : 0 ≤ D) {a h : ℝ} {b i j : ℕ} (h0 : 0 ≤ h)
    (hb : a ≤ h * 2^b) (hij : j + b ≤ i) (ht : t₀ ≤ Shells.Variables.radius j) :
    hole (ageScales X A) (ageRadius X j) D a ≤ hole (ageScales X A) (ageRadius X i) D h := by
  have h2 : Shells.Variables.radius j * 2^b ≤ Shells.Variables.radius i := by
    simp only [Shells.Variables.radius, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hij
  have h3 : 0 < Shells.Variables.radius j := by unfold Shells.Variables.radius; positivity
  have hw := mul_le_mul_of_nonneg_left (width_mono hA ht (show j ≤ i by omega)) hD
  intro p
  unfold hole
  by_cases hp : |(p.1 : ℝ)| ≤ D * (ageScales X A).W (ageRadius X j)
  · rw [ite_eq_left hp, ite_eq_left (hp.trans hw)]
    refine Real.toNNReal_le_toNNReal ?_
    unfold ageRadius
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ X.pos.le
    calc _ ≤ (h * 2^b) * Shells.Variables.radius j := mul_le_mul_of_nonneg_right hb h3.le
      _ = h * (Shells.Variables.radius j * 2^b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
  · rw [ite_eq_right hp]; exact zero_le

end OneDiagram

end TetrominoDeposition.Mix.Realize
