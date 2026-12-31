/-
Le Chen. Splice a high prefix, a connection and a straight winner. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Future
public import TetrominoDeposition.Speed.AffineTails.LTShortfall

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

def reach (h A : ℝ) := 6*A/h + 4

def loss (u ν h g A M : ℝ) :=
  3*A + (|u|+h) * (2*(reach h A+1)) + M * (|g| + |ν| * h)

lemma straight {h θ A W D r x : ℝ} (hh : 0 < h) (ht : |θ| ≤ h/4)
    (ha : 0 < A) (hw : W ≤ 2*D)
    (hu : r + h/2 * |x| ≤ A*W) (hl : -(A*D) ≤ r) :
    |x| ≤ (6*A/h)*D ∧ -(3*A*D) ≤ r + θ*x := by
  have h1 := mul_le_mul_of_nonneg_left hw ha.le
  have h2 : h*|x| ≤ 6*A*D := by linarith
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm _ h]
    exact h2
  · have he := mul_le_mul_of_nonneg_right ht (abs_nonneg x)
    rw [← abs_mul] at he
    linarith [(neg_le_abs (θ*x)), mul_nonneg hh.le (abs_nonneg x)]

lemma link_geometry {u ν h g θ A M D : ℝ} (hh : 0 < h) (hθ : |θ| ≤ h/4)
    (_ha : 0 < A) (_hd : 1 ≤ D) {m L : ℕ} (hm : (m:ℝ) ≤ M*D)
    (hL : (L:ℝ) ≤ (reach h A+1)*D) {y z b : ℤ} (hy : y ∈ band b L)
    (hz : z ∈ band b L) :
    -(loss u ν h g A M * D) ≤ (u+θ)*((y:ℝ)-z) - (m:ℝ)*(g+ν*θ) - 3*A*D := by
  have hθ' : |θ| ≤ h := by linarith
  have hyz := abs_sub_le (y:ℝ) b z
  rw [abs_sub_comm (b:ℝ)] at hyz
  have hyz' : |(y:ℝ)-z| ≤ 2*((reach h A+1)*D) := by
    linarith [mem_band.mp hy,mem_band.mp hz]
  have he := mul_le_mul ((abs_add_le u θ).trans (add_le_add le_rfl hθ')) hyz'
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at he
  have hv : |g+ν*θ| ≤ |g|+|ν| * h := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hθ' (abs_nonneg _)
  have hf := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) (Nat.cast_nonneg m)
  have hi := mul_le_mul_of_nonneg_right hm (show 0 ≤ |g|+|ν| * h by positivity)
  unfold loss
  linarith [neg_le_abs ((u+θ)*((y:ℝ)-z)),hf,hi]

lemma in_band {D A h : ℝ} (hh : 0 < h) (ha : 0 < A) (hd : 1 ≤ D)
    {x y : ℤ} {p j : ℝ} (hy : j+p ≤ y) (hy' : (y:ℝ) ≤ j+p+D)
    (hx : |(x:ℝ) - ⌊j⌋ - p| ≤ (6*A/h)*D) :
    y ∈ band ⌊j+p⌋ (width (reach h A) D) ∧ x ∈ band ⌊j+p⌋ (width (reach h A) D) := by
  have he : (6*A/h + 4)*D ≤ (width (reach h A) D : ℝ) := Nat.le_ceil _
  have hn : 0 ≤ (6*A/h)*D := mul_nonneg (by positivity) (by linarith)
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hj := Int.floor_le j
  have hk := Int.lt_floor_add_one j
  have hf := Int.floor_le (j+p)
  have hg := Int.lt_floor_add_one (j+p)
  rw [mem_band, mem_band, abs_le, abs_le]
  constructor <;> constructor <;> linarith
end TetrominoDeposition.Speed.RaysPaths
