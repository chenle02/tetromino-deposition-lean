/-
Le Chen. T:line-variance. Expected rise at one written column.
The two ends of the reader interval have the same mean as that column.
-/
module

public import TetrominoDeposition.LineVariance.InsertionBounds.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.LineVariance.B2

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {j : ℕ}

lemma mean_le {f g : Surface L → ℝ} (h : ∀ H, f H ≤ g H) :
    mean L μ j f ≤ mean L μ j g :=
  integral_mono Integrable.of_finite Integrable.of_finite fun _ => h _

lemma mean_const (a : ℝ) : mean L μ j (fun _ => a) = a := by
  rw [mean, integral_const, probReal_univ, one_smul]

lemma mean_add (f g : Surface L → ℝ) :
    mean L μ j (fun h => f h + g h) = mean L μ j f + mean L μ j g :=
  integral_add Integrable.of_finite Integrable.of_finite

lemma mean_sub (f g : Surface L → ℝ) :
    mean L μ j (fun h => f h - g h) = mean L μ j f - mean L μ j g :=
  integral_sub Integrable.of_finite Integrable.of_finite

omit [IsProbabilityMeasure μ] in
lemma mean_mul (r : ℝ) (f : Surface L → ℝ) :
    mean L μ j (fun h => r * f h) = r * mean L μ j f :=
  integral_const_mul _ _

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Surface L → ℝ) :
    mean L μ j (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, mean L μ j (f i) :=
  integral_finsetSum s (f := fun i u => f i (run (List.ofFn u) 0))
    fun _ _ => Integrable.of_finite

/-- A peak has to be reached from both endpoints. -/
lemma peak (f : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    2 * f k ≤ f 0 + f n + ∑ i ∈ Finset.range n, |f (i+1) - f i| := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this, two_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : k ≤ n
    · linarith only [ih k h, neg_le_abs (f (n+1) - f n)]
    · have : k = n + 1 := by omega
      rw [this]
      linarith only [ih n le_rfl, le_abs_self (f (n+1) - f n)]

variable {g : Mark} {i : ℤ}

omit [NeZero L] in
/-- Include both exterior readers even for a supported piece. The interval
runs from x-1 to x+w and contains w+1 bonds. -/
lemma launch_peak (hL : 9 ≤ L) (hi : i ∈ footprint g) (x : ZMod L) (h : Surface L) :
    let n := Landing.width g + 1
    2 * launch h (x,g) (x+i) ≤
      8 + h (x-1) + h (x-1+(n : ZMod L)) +
        ∑ b ∈ Finset.range n, |h (x-1+(b : ZMod L)+1) - h (x-1+b)| := by
  intro n
  rw [on_foot (a := (x,g)) (width_lt hL g) hi]
  obtain ⟨c,hc,he⟩ := (Cell.real_row hi (fun b => h (x+b))).1
  rw [← he]
  have hw : (weight g i c : ℝ) ≤ 4 := by
    exact_mod_cast ((step_bounds g i hi).2.2 c hc).2.2
  obtain ⟨hl,hr⟩ := reader_range g c hc
  have hk : (c+1).toNat ≤ n := by unfold n; omega
  have heq : x - 1 + ((c+1).toNat : ZMod L) = x + c := by
    have hcast : ((c+1).toNat : ℤ) = c+1 := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, hcast, Int.cast_add, Int.cast_one]
    ring
  have hp := peak (fun b => h (x-1+(b : ZMod L))) n _ hk
  simp only [heq, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at hp
  simp only
  linarith only [hp,hw]

lemma slope_nonneg (L : ℕ) [NeZero L] (μ : Measure Mark) (j : ℕ) :
    0 ≤ countSlope L μ j :=
  integral_nonneg fun _ => abs_nonneg _

variable (μ) (j)

lemma rise_upper (hL : 9 ≤ L) (hi : i ∈ footprint g) (x : ZMod L) :
    mean L μ j (fun h => launch h (x,g) (x+i) - h (x+i)) ≤
      4 + ((Landing.width g : ℝ) + 1) * countSlope L μ j / 2 := by
  have hp := mean_le (μ := μ) (j := j) (fun h => launch_peak hL hi x h)
  simp only [mean_mul, mean_add, mean_const, mean_column μ hL, mean_sum, mean_bond μ hL,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hp
  rw [mean_sub, mean_column μ hL]
  linarith only [hp]

omit [IsProbabilityMeasure μ] in
lemma uniform_upper (g : Mark) (L : ℕ) [NeZero L] :
    4 + ((Landing.width g : ℝ) + 1) * countSlope L μ j / 2 ≤
      4 + 5 * countSlope L μ j / 2 := by
  have hw : (Landing.width g : ℝ) ≤ 4 := by exact_mod_cast (sizes g).2.1
  have h := mul_le_mul_of_nonneg_right hw (slope_nonneg L μ j)
  linarith only [h]

/-- A neighbouring reader with nonnegative reward yields half the bond
oscillation in expectation. The two possible orientations have the same
absolute difference and require no reflection invariance. -/
lemma rise_lower (hL : 9 ≤ L) (hg : Cell.interacting g)
    (hi : i ∈ footprint g) (x : ZMod L) :
    countSlope L μ j / 2 ≤ mean L μ j (fun h => launch h (x,g) (x+i) - h (x+i)) := by
  obtain ⟨c,hc,hadj,hc0⟩ := adjacent g hg i hi
  have hb : mean L μ j (fun h => |h (x+c) - h (x+i)|) = countSlope L μ j := by
    rcases hadj with rfl | rfl
    · simp only [Int.cast_add, Int.cast_one, ← add_assoc]
      exact mean_bond μ hL j _
    · simp only [Int.cast_add, Int.cast_one, ← add_assoc]
      rw [← mean_bond μ hL j (x+c)]
      exact congrArg (mean L μ j) (funext fun h => abs_sub_comm _ _)
  have hp (h : Surface L) :
      |h (x+c) - h (x+i)| ≤ 2 * launch h (x,g) (x+i) - h (x+i) - h (x+c) := by
    have h₁ := launch_grows (a := (x,g)) (width_lt hL g) h (x+i)
    have h₂ : h (x+c) ≤ launch h (x,g) (x+i) := by
      rw [on_foot (a := (x,g)) (width_lt hL g) hi]
      exact (le_add_of_nonneg_right (show (0 : ℝ) ≤ weight g i c by exact_mod_cast hc0)).trans
        ((Cell.real_row hi (fun b => h (x+b))).2 (mem_image_of_mem _ hc))
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂]
  have hav := mean_le (μ := μ) (j := j) hp
  rw [hb, mean_sub, mean_sub, mean_mul, mean_column μ hL, mean_column μ hL] at hav
  rw [mean_sub, mean_column μ hL]
  linarith only [hav]

end TetrominoDeposition.LineVariance.B2
