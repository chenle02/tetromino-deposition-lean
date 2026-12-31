/-
Le Chen. Unit A3 AffineCombination: deterministic geometry and independence
helpers for `Translates`. Strip monotonicity in radius and loss, integer grid
centres at scale `d` with fixed strip parameter `R`, and `iIndepSet` of event
preimages from `iIndepFun`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.ScaleD
import Mathlib.MeasureTheory.MeasurableSpace.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma inStrip_false_mono {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {v ν T R loss R' loss' : ℝ} {p : ℤ} {ω : Ω}
    (h : inStrip X v ν T R loss p false ω) (hR : R ≤ R') (hl : loss ≤ loss') :
    inStrip X v ν T R' loss' p false ω := by
  obtain ⟨cs, x, y, q, hr, hwin, hrew, hpos⟩ := h
  refine ⟨cs, x, y, q, hr, hwin, ?_, ?_⟩
  · linarith only [hrew, hl]
  · intro s hs z later earlier a b' hl1 hl2 he1 he2
    exact (hpos s hs z later earlier a b' hl1 hl2 he1 he2).trans hR

lemma exists_grid_b {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℝ, 1 ≤ d → ∃ b : Fin m → ℤ,
      (∀ i, |(b i : ℝ)| + R * d ≤ A * d) ∧
      (∀ i j, i ≠ j → 2 * R * d + 2 < |(b i : ℝ) - b j|) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hApos : (0 : ℝ) < (m : ℝ) * (2 * R + 4) + R + 1 := by nlinarith
  refine ⟨(m : ℝ) * (2 * R + 4) + R + 1, hApos, ?_⟩
  intro d hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd
  have hRd : (0 : ℝ) < R * d := mul_pos hR hd0
  let s : ℤ := ⌊2 * R * d + 2⌋ + 1
  have hs_def : ((s : ℤ) : ℝ) = (⌊2 * R * d + 2⌋ : ℝ) + 1 := by simp [s]
  have hs_lt : 2 * R * d + 2 < (s : ℝ) := by
    rw [hs_def]
    have h := Int.lt_floor_add_one (2 * R * d + 2)
    linarith only [h]
  have hs_le : (s : ℝ) ≤ 2 * R * d + 3 := by
    rw [hs_def]
    have h := Int.floor_le (2 * R * d + 2)
    linarith only [h]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith only [hs_lt, hRd, hR]
  refine ⟨fun i => (i.val : ℤ) * s, ?_, ?_⟩
  · intro i
    have hbi : ((fun i => (i.val : ℤ) * s) i : ℝ) = (i.val : ℝ) * (s : ℝ) := by
      push_cast
      ring
    rw [hbi, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i.val) hs_pos.le)]
    have hiv : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt i.isLt
    have h3 : (3 : ℝ) ≤ 4 * d := by linarith only [hd]
    have hs_le' : (s : ℝ) ≤ (2 * R + 4) * d := by
      have he : (2 * R + 4) * d = 2 * R * d + 4 * d := by ring
      rw [he]
      linarith only [hs_le, h3]
    have hmul : (i.val : ℝ) * (s : ℝ) ≤ (m : ℝ) * ((2 * R + 4) * d) := by
      apply mul_le_mul hiv hs_le' hs_pos.le hm0
    have hA' : (m : ℝ) * ((2 * R + 4) * d) + R * d ≤
        ((m : ℝ) * (2 * R + 4) + R + 1) * d := by
      have he1 : (m : ℝ) * ((2 * R + 4) * d) + R * d =
          ((m : ℝ) * (2 * R + 4) + R) * d := by ring
      have he2 : ((m : ℝ) * (2 * R + 4) + R + 1) * d =
          ((m : ℝ) * (2 * R + 4) + R) * d + 1 * d := by ring
      rw [he1, he2]
      have hpos2 : (0 : ℝ) < 1 * d := by linarith only [hd0]
      linarith only [hpos2.le]
    linarith only [hmul, hA']
  · intro i j hij
    have hiv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hivZ : (i.val : ℤ) ≠ (j.val : ℤ) := by exact_mod_cast hiv
    have hz : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ)| := by
      rcases lt_or_gt_of_ne hivZ with hlt | hgt
      · rw [abs_of_neg (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        omega
    have hr : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by exact_mod_cast hz
    have heq : ((fun i => (i.val : ℤ) * s) i : ℝ) - ((fun i => (i.val : ℤ) * s) j : ℝ) =
        ((i.val : ℝ) - (j.val : ℝ)) * (s : ℝ) := by push_cast; ring
    rw [heq, abs_mul, abs_of_pos hs_pos]
    have hprod : (1 : ℝ) * (s : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hr hs_pos.le
    rw [one_mul] at hprod
    linarith only [hs_lt, hprod]

lemma iIndepSet_of_iIndepFun_preimage {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} {ι : Type*} {f : ι → Ω → β}
    (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f μ)
    {V : ι → Set β} (hV : ∀ i, MeasurableSet (V i)) :
    iIndepSet (fun i => f i ⁻¹' V i) μ := by
  have hmeas : ∀ i, MeasurableSet (f i ⁻¹' V i) := fun i => hf i (hV i)
  apply (iIndepSet_iff_meas_biInter hmeas).mpr
  intro s'
  have hs : ∀ i, i ∈ s' →
      MeasurableSet[MeasurableSpace.comap (f i) _] (f i ⁻¹' V i) :=
    fun i _ => ⟨V i, hV i, rfl⟩
  exact hind.meas_biInter hs

end A3
end Rays
end TetrominoDeposition.Speed
