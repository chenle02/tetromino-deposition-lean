/-
Le Chen. Proof: m paths joined at one slope. The positive excess of the
tilted maximum over one is paid by the growth of the normalized means and by the error of an
average of m independent copies. E:mix-n-39-6. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExcessScale
public import TetrominoDeposition.Mix.ExcessMoment
import TetrominoDeposition.Cell.PhysicalExcess.JoinProof
import TetrominoDeposition.Cell.PhysicalExcess.Normalize
import TetrominoDeposition.Speed.GradientMoment
import TetrominoDeposition.Ages.SpeedInputSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Excess

open Graphical Cell
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The score at the slope u over the age t in units of its mean gain t K(u). -/
def norm (u t : ℝ) (y : ℤ) (ω : S) : ℝ := (X.score 0 t u y ω - t * X.speed 0) / (t * gainAt X u)

/-- The mean of the normalized score. -/
def normMean (u t : ℝ) : ℝ := ∫ ω, norm X u t 0 ω ∂X.law

/-- The mean overrun E (𝒯 - 1)₊. -/
def overrun (u b t : ℝ) : ℝ := ∫ ω, max (tilt X u b t 0 ω - 1) 0 ∂X.law

variable {t u : ℝ}

lemma norm_eq (ht : 0 ≤ t) (u : ℝ) (y : ℤ) : norm X u t y =
    PhysicalExcess.scaled X.N X.B (flatSpeed X) (u / X.d) (X.d * gainAt X u) (X.physical t) y := by
  have hd := X.d_pos.ne'
  funext ω
  rw [norm, PhysicalExcess.scaled, centred_eq X ht, physical_coe X ht, alpha_eq]
  field_simp

/-- The mean is at most one at every age, by superadditivity. -/
lemma normMean_le (ht : 0 < t) (hu : 0 < u) : normMean X u t ≤ 1 := by
  have := X.prob
  have hg := gainAt_pos X hu
  have hi := Ages.SpeedInputProof.score_int X 0 t u 0
  have hm : ∫ ω, X.score 0 t u 0 ω ∂X.law ≤ t * X.speed u := Speed.mean_le X u ht.le
  unfold normMean norm
  rw [integral_div, integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    div_le_one (by positivity)]
  unfold gainAt
  linarith

variable {X} {s a b C η : ℝ} {m : ℕ}

/-- The second moment and the lower bound of the mean pass to the normalized score. -/
lemma norm_moment (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) (hC : 0 < C)
    (hle : u * b ^ 2 ≤ t * gainAt X u) (hi : MemLp (tilt X u b t 0) 2 X.law)
    (h2 : ∫ ω, tilt X u b t 0 ω ^ 2 ∂X.law ≤ C ^ 2) :
    MemLp (norm X u t 0) 2 X.law ∧ ∫ ω, norm X u t 0 ω ^ 2 ∂X.law ≤ C ^ 2 ∧
      -C ≤ normMean X u t := by
  have := X.prob
  have hd := X.d_pos
  unfold normMean
  rw [tilt_eq X ht.le] at hi h2
  rw [norm_eq X ht.le]
  refine PhysicalExcess.scaled_moment X.clocks (by positivity) ?_ hC hi h2
  rw [physical_coe X ht.le, alpha_eq]
  calc u / X.d * b ^ 2 = u * b ^ 2 / X.d := by ring
    _ ≤ t * gainAt X u / X.d := by gcongr
    _ = _ := by field_simp

/-- **E:mix-n-39-6** for one step from the age s to the age t = m s. -/
theorem join_step (hs : 0 < s) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : t = m * s) (hη : 0 < η) (hη' : η ≤ 1) (hle : u * a ^ 2 ≤ s * gainAt X u)
    (hi : MemLp (tilt X u a s 0) 2 X.law) (h2 : ∫ ω, tilt X u a s 0 ω ^ 2 ∂X.law ≤ C ^ 2)
    (hlow : u * b ^ 2 ≤ t * gainAt X u) (hup : t * gainAt X u ≤ (1 + η) * (u * b ^ 2)) :
    0 ≤ normMean X u t - normMean X u s ∧
      overrun X u b t ≤ 2 * (normMean X u t - normMean X u s + C / Real.sqrt m) + η := by
  have := X.prob
  have hd := X.d_pos
  have hg := gainAt_pos X hu
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < t := ht ▸ mul_pos hm' hs
  obtain ⟨hn, hn2, -⟩ := norm_moment hs hu ha hC hle hi h2
  have hone := normMean_le X hs hu
  have hts : (X.physical t : ℝ) = m * (X.physical s : ℝ) := by
    rw [physical_coe X ht0.le, physical_coe X hs.le, ht, mul_div_assoc]
  unfold normMean at hone ⊢
  rw [norm_eq X hs.le] at hn hn2 hone ⊢
  rw [norm_eq X ht0.le]
  have hs' : 0 < (X.physical s : ℝ) := by
    rw [physical_coe X hs.le]
    exact div_pos hs X.pos
  obtain ⟨h₁, h₂⟩ :=
    PhysicalExcess.joined_overrun X.clocks hs' (mul_pos hd hg) hm hts hC hn hn2 hone
  refine ⟨h₁, ?_⟩
  unfold overrun
  rw [tilt_eq X ht0.le]
  have he : (X.physical t : ℝ) * (X.d * gainAt X u) = t * gainAt X u / X.d := by
    rw [physical_coe X ht0.le, alpha_eq]
    field_simp
  refine (PhysicalExcess.tilted_overrun (k := X.d * gainAt X u) X.clocks hη hη' (by positivity)
    ?_ ?_).trans (add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two) le_rfl)
  · rw [he]
    calc u / X.d * b ^ 2 = u * b ^ 2 / X.d := by ring
      _ ≤ _ := by gcongr
  · rw [he]
    calc t * gainAt X u / X.d ≤ (1 + η) * (u * b ^ 2) / X.d := by gcongr
      _ = _ := by ring

end TetrominoDeposition.Mix.Excess
