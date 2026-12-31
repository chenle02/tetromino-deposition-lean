/-
Le Chen. A reserve depending on both ratios of the radii. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Descent
public import TetrominoDeposition.Shells.Variables.Bounded

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

/-- The scale and reserve at every level are deterministic and do
not refer to choices used at earlier levels. -/
def stretch (j : ℕ) (t : ℝ) := max (t/radius j) (radius j/t)
def reserve (σ K : ℝ) (j : ℕ) (t : ℝ) := K * stretch j t ^ σ

lemma stretch_lo (j : ℕ) (ht : 0 < t) : 1 ≤ stretch j t := by
  rcases le_total (radius j) t with h|h
  · exact le_max_of_le_left ((one_le_div (radius_pos _)).mpr h)
  · exact le_max_of_le_right ((one_le_div ht).mpr h)

lemma reserve_lo (j : ℕ) (hσ : 0 < σ) (hK : 0 ≤ K) (ht : 0 < t) :
    K ≤ reserve σ K j t :=
  le_mul_of_one_le_right hK (Real.one_le_rpow (stretch_lo _ ht) hσ.le)

lemma reserve_hi (j : ℕ) (h1 : σ ≤ 1) (hK : 0 ≤ K)
    (ht : 0 < t) (hl : radius j ≤ U*t) (hu : t ≤ U*radius j) :
    reserve σ K j t ≤ K*U := by
  apply mul_le_mul_of_nonneg_left _ hK
  refine (Real.rpow_le_rpow_of_exponent_le (stretch_lo j ht) h1).trans ?_
  rw [Real.rpow_one]
  exact max_le ((div_le_iff₀ (radius_pos _)).mpr hu) ((div_le_iff₀ ht).mpr hl)

lemma stretch_change (j : ℕ) (hT : 0 < T) (ht : 0 < t) (hU : 0 ≤ U)
    (hl : T ≤ U*t) (hu : t ≤ U*T) : stretch j T ≤ U * stretch j t := by
  have hr := radius_pos j
  refine max_le ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hU)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl hr.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hU)
    rw [← mul_div_assoc,div_le_div_iff₀ hT ht,mul_right_comm,mul_comm (U*T)]
    exact mul_le_mul_of_nonneg_left hu hr.le

lemma reserve_change (j : ℕ) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hT : 0 < T) (ht : 0 < t) (hU : 0 ≤ U) (hl : T ≤ U*t) (hu : t ≤ U*T) :
    reserve σ K j T ≤ U^σ * reserve σ K j t := by
  have h := Real.rpow_le_rpow (zero_le_one.trans (stretch_lo j hT))
    (stretch_change j hT ht hU hl hu) hσ.le
  rw [Real.mul_rpow hU (zero_le_one.trans (stretch_lo _ ht))] at h
  rw [reserve,reserve,mul_left_comm (U^σ)]
  exact mul_le_mul_of_nonneg_left h hK

end TetrominoDeposition.Shells.Variables
