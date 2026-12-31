/-
Le Chen. Compare slope cutoffs through the allowance per unit time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Cutoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ C u cap r p D E : ℝ}

/-- Rescale any feasible slope at the larger allowance per unit time.
The estimate holds also when the larger cutoff is the cap. -/
lemma cutoff_order (hs : X.SpeedInput a γ C) (hc : 0 < cap) (u : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hD : 0 < D) (hE : 0 < E) (hle : D/r ≤ E/p) :
    X.cutoff u cap r D ≤ X.cutoff u cap p E ∧
    (D/r)/(E/p) * X.cutoff u cap p E ≤ X.cutoff u cap r D := by
  have hg := cutoff_greatest hs hc hr hD u
  have hk := cutoff_greatest hs hc hp hE u
  have hq := div_pos hE hp
  let t := (D/r)/(E/p)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨(div_pos (div_pos hD hr) hq).le,
    (div_le_one hq).mpr hle⟩
  constructor
  · exact hk.2 ⟨hg.1.1,(le_div_iff₀' hp).mp (((le_div_iff₀' hr).mpr hg.1.2).trans hle)⟩
  have h₀ := hk.1.1.1
  refine hg.2 ⟨⟨mul_nonneg ht.1 h₀,(mul_le_of_le_one_left h₀ ht.2).trans hk.1.1.2⟩,?_⟩
  refine (le_div_iff₀' hr).mp ((curvature_scale hs ht u _).trans ?_)
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hp).mpr hk.1.2) ht.1).trans_eq
    (div_mul_cancel₀ _ hq.ne')

lemma cutoff_size (hs : X.SpeedInput a γ C) (hc : 0 < cap)
    (hr : 0 < r) (hD : 0 < D) (u : ℝ) :
    D / X.cutoff u cap r D ≤ (1 + 1/cap) * (r+D) := by
  have h₀ := cutoff_lower hs hc hr hD u
  rw [add_mul,one_mul]
  rcases min_le_iff.mp h₀ with h|h
  · refine (div_le_div_of_nonneg_left hD.le hc h).trans ?_
    refine le_add_of_nonneg_of_le (add_pos hr hD).le ?_
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hr.le) hc.le
  refine (div_le_div_of_nonneg_left hD.le (div_pos hD hr) h).trans ?_
  rw [div_div_cancel₀ hD.ne']
  exact (le_add_of_nonneg_right hD.le).trans
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg zero_le_one hc.le) (add_pos hr hD).le))

end Diagram

end TetrominoDeposition.Ages
