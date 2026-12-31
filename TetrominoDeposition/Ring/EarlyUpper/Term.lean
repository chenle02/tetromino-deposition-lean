/-
Le Chen. One term of the decomposition: centre it and apply the colour bound. Book, Chapter 17
(5B).
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Target
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.EarlyUpper

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of a variable is at most its fourth norm. -/
lemma abs_integral_le {Z : Ω → ℝ} (hZ : MemLp Z 4 P) : |∫ ω, Z ω ∂P| ≤ lpNorm Z 4 P := by
  have h1 : MemLp Z 1 P := hZ.mono_exponent (by norm_num)
  calc |∫ ω, Z ω ∂P| ≤ ∫ ω, ‖Z ω‖ ∂P := abs_integral_le_integral_abs
    _ = lpNorm Z 1 P := (lpNorm_one_eq_integral_norm h1.aestronglyMeasurable).symm
    _ ≤ lpNorm Z 4 P := by
      rw [lpNorm, lpNorm]
      exact ENNReal.toReal_mono hZ.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- Centring at most doubles the fourth norm. -/
lemma centre {Z : Ω → ℝ} (hZ : MemLp Z 4 P) :
    MemLp (fun ω => Z ω - ∫ ξ, Z ξ ∂P) 4 P ∧
      lpNorm (fun ω => Z ω - ∫ ξ, Z ξ ∂P) 4 P ≤ 2 * lpNorm Z 4 P := by
  have hc : MemLp (fun _ : Ω => ∫ ξ, Z ξ ∂P) 4 P := memLp_const _
  refine ⟨hZ.sub hc, ?_⟩
  calc lpNorm (fun ω => Z ω - ∫ ξ, Z ξ ∂P) 4 P
      ≤ lpNorm Z 4 P + lpNorm (fun _ : Ω => ∫ ξ, Z ξ ∂P) 4 P := lpNorm_sub_le hZ (by norm_num)
    _ = lpNorm Z 4 P + |∫ ξ, Z ξ ∂P| := by
      rw [lpNorm_const' (by norm_num) (by norm_num)]
      simp
    _ ≤ 2 * lpNorm Z 4 P := by linarith [abs_integral_le hZ]

/-- The spatial mean of centred variables is the centred spatial mean. -/
lemma mean_centre {L : ℕ} [NeZero L] {Z : ZMod L → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 4 P) (ω : Ω) :
    mean (fun i => Z i ω - ∫ ξ, Z i ξ ∂P) =
      mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P := by
  have hi : ∀ i, Integrable (Z i) P := fun i => (hZ i).integrable (by norm_num)
  simp only [mean]
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i), Finset.sum_sub_distrib, sub_div]

/-- One term: variables with fourth norms at most h, independent within each
colour, have a centred spatial mean of fourth norm at most 4 h √(k/L). -/
lemma term_mean.{u} (hcm : ColourMoment.{u}) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} [NeZero L] (Z : ZMod L → Ω → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) {h : ℝ} (hb : ∀ i, lpNorm (Z i) 4 P ≤ h)
    (k : ℕ) (colour : ZMod L → Fin k)
    (hind : ∀ c, iIndepFun (fun i : ↥(Finset.univ.filter (fun i => colour i = c)) => Z i.val) P) :
    MemLp (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ∧
      lpNorm (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ≤
        4 * h * Real.sqrt ((k:ℝ) / L) := by
  let X : ZMod L → Ω → ℝ := fun i ω => Z i ω - ∫ ξ, Z i ξ ∂P
  have h0 : 0 ≤ h := (ENNReal.toReal_nonneg).trans (hb 0)
  have hX : ∀ i, MemLp (X i) 4 P := fun i => (centre (hZ i)).1
  have hXb : ∀ i, lpNorm (X i) 4 P ≤ 2 * h := fun i => (centre (hZ i)).2.trans (by linarith [hb i])
  have hX0 : ∀ i, (∫ ω, X i ω ∂P) = 0 := by
    intro i
    simp only [X]
    rw [integral_sub ((hZ i).integrable (by norm_num)) (integrable_const _), integral_const]
    simp
  have hXi : ∀ c, iIndepFun (fun i : ↥(Finset.univ.filter (fun i => colour i = c)) => X i.val) P :=
    fun c => (hind c).comp (fun i x => x - ∫ ξ, Z i.val ξ ∂P) (fun i => measurable_sub_const _)
  obtain ⟨-, hm, hl⟩ := hcm L k colour Ω P X (2*h) (by linarith) hX hX0 hXb hXi
  have he : (fun ω => mean (fun i => X i ω)) =
      fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P :=
    funext fun ω => mean_centre hZ ω
  rw [← he]
  exact ⟨hm, hl.trans (le_of_eq (by ring))⟩

end TetrominoDeposition.Ring.EarlyUpper
