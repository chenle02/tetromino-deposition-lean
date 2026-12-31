/-
Le Chen. A common site for all finite lists with starts in the smaller band. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyFailure
public import TetrominoDeposition.Shells.Selected.RallyWindow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {G : ℝ → Ω → ℝ} {R : Measure Ω'} [IsProbabilityMeasure R]
  {f : Ω' → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- Charge a single oscillation over the band and test the zero-offer list.
Both events precede the choice of the priced problems. -/
theorem common (hf : Measurable f) (hh : Heights P G R f)
    (hs : ∀ᵐ ω ∂R, RegularAxis (f ω) ∧ FiniteSearch (f ω))
    (hl : ∀ X, RegularAxis X → Cutting X ∧ Planarity X)
    (hp : S.Physical v) (hm : Frequent R f S) : Common R f S := by
  intro κ hk
  have he := Rally.all_choices hh hs hl
  obtain ⟨C,hC,hg⟩ := hh
  obtain ⟨θ,c,D,hθ,hc,hD,hu⟩ :=
    hm 2 (κ/2) one_le_two ⟨half_pos hk.1,by linarith only [hk.2]⟩
  let e := κ/2*S.a
  have he' : 0 < e := mul_pos (half_pos hk.1) hp.a_pos
  have h₁ := zero_lt_one.trans_le hC
  have h₂ := zero_lt_one.trans_le hp.R_ge
  refine ⟨e/2,min c e,D+8*C*S.R,half_pos he',lt_min hc he',
    add_pos hD (mul_pos (mul_pos (by norm_num) h₁) h₂),?_⟩
  filter_upwards [Rally.window hp hk hθ,hg,hu] with T hwin hg' hu'
  obtain ⟨hT,hA,hB,hfit,hspan,hr,hbudget⟩ := hwin
  obtain ⟨H,ho,_,hatt⟩ := hg' 0 le_rfl
  obtain ⟨m,hm,hsite,hband⟩ := Rally.band_list (sq_nonneg (S.B (T^(1-κ))))
  have hfit' : ∀ i, |(hsite i:ℝ)| ≤ T^(2:ℝ) := by
    intro i
    have h := hband.1 i
    change |(hsite i:ℝ)-0| ≤ _ at h
    rw [sub_zero] at h
    exact h.trans hfit
  have ht := zero_lt_one.trans_le hT
  have hw := hu' m hm hsite hfit' (fun _ => 0)
  refine Rally.failure hf hs hl (he T ht) ?_ ho hC hp.R_ge hD hT hA hB hspan
    (Real.rpow_nonneg ht.le _) hbudget hr hm hband hw
  filter_upwards [hatt] with ω hω x
  exact (hω x).1

end TetrominoDeposition.Shells.Selected
