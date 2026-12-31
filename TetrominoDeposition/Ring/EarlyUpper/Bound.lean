/-
Le Chen. The bound on one term of the decomposition, in both branches of the colouring. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyUpper.Colours
public import TetrominoDeposition.Ring.EarlyUpper.Term

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.EarlyUpper

open Graphical Lift Confined

/-- Both branches give √(k/L) ≤ 3 √r / √L. -/
lemma colour_sqrt {L k : ℕ} [NeZero L] {r : ℝ} (hr : 1 ≤ r)
    (hk : (k:ℝ) ≤ 4*r + 2 ∨ ((k:ℝ) = L ∧ (L:ℝ) ≤ 4*r)) :
    Real.sqrt ((k:ℝ) / L) ≤ 3 * Real.sqrt r / Real.sqrt L := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [Real.sqrt_div' _ hL.le, div_le_div_iff_of_pos_right hsL]
  rcases hk with hk | ⟨hk, hLr⟩
  · calc Real.sqrt k ≤ Real.sqrt (9 * r) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 * Real.sqrt r := by
        rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3^2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  · calc Real.sqrt k = Real.sqrt L := by rw [hk]
      _ ≤ Real.sqrt (9 * r) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 * Real.sqrt r := by
        rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3^2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- One term: fourth norms at most h at every site; either the windows of
radius r cover the ring (L ≤ 4r), or the term is read a.s. from the local data
on the windows of radius r. The centred spatial mean is at most 12 h √r / √L. -/
lemma term_bound.{u} (hcm : ColourMoment.{u}) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    (hm : MarkedClocks α P N M) {L : ℕ} [NeZero L] (s t : Time) (Z : ZMod L → Ω → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) {h : ℝ} (hh : ∀ i, lpNorm (Z i) 4 P ≤ h) {r : ℝ} (hr : 1 ≤ r)
    (hcase : (L:ℝ) ≤ 4*r ∨ ∃ g : ZMod L → (Cell.Observation → ℕ) → ℝ, (∀ i, Measurable (g i)) ∧
      ∀ i, Z i =ᵐ[P] fun ω => g i (localData (window i r) s t (rep L) (N ω) (M ω))) :
    MemLp (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ∧
      lpNorm (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ≤
        12 * h * Real.sqrt r / Real.sqrt L := by
  have h0 : 0 ≤ h := (ENNReal.toReal_nonneg).trans (hh 0)
  have fin : ∀ k : ℕ, Real.sqrt ((k:ℝ) / L) ≤ 3 * Real.sqrt r / Real.sqrt L →
      (MemLp (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ∧
        lpNorm (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ≤
          4 * h * Real.sqrt ((k:ℝ) / L)) →
      (MemLp (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ∧
        lpNorm (fun ω => mean (fun i => Z i ω) - ∫ ξ, mean (fun i => Z i ξ) ∂P) 4 P ≤
          12 * h * Real.sqrt r / Real.sqrt L) := by
    intro k hk ⟨m, l⟩
    refine ⟨m, l.trans ?_⟩
    calc 4 * h * Real.sqrt ((k:ℝ) / L) ≤ 4 * h * (3 * Real.sqrt r / Real.sqrt L) := by gcongr
      _ = 12 * h * Real.sqrt r / Real.sqrt L := by ring
  rcases hcase with hL | ⟨g, hg, hae⟩
  · exact fin L (colour_sqrt hr (Or.inr ⟨rfl, hL⟩))
      (term_mean hcm Z hZ hh L (single L) (fun c => single_indep Z c))
  · have hr0 : 0 ≤ r := by linarith
    exact fin _ (colour_sqrt hr (Or.inl (far_card r hr0)))
      (term_mean hcm Z hZ hh _ (fun x => colour L (⌊2*r⌋₊ + 1) (Nat.add_one_pos ⌊2*r⌋₊) x)
        (fun c => reader_indep hm s t Z g hg hae c))

end TetrominoDeposition.Ring.EarlyUpper
