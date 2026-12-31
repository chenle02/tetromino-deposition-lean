/-
Le Chen. Fix the scale exponent for the small interval and all-layer bounds. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpecializeFit
public import TetrominoDeposition.Shells.Diameter.SpecializeLayers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Shells.Diameter.Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {K P κ : ℝ}

lemma small (h : Family D.μ D.S K) (hP : 1 ≤ P) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    SmallInterval D.μ D.S P K κ := by
  obtain ⟨d,hd⟩ := pick_d D.physical
  have hJ : 1 ≤ P/κ+1 := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hP) hκ.1.le)
  obtain ⟨C,t₀,hC,_,he⟩ := h _ hJ d hd
  refine ⟨κ*meshExponent D.S d,C,mul_pos hκ.1 (mesh_pos D.physical hd).1,
    zero_lt_one.trans_le hC,?_⟩
  have hu : κ ≤ 1-κ := by linarith only [hκ.2]
  have hm := tendsto_rpow_atTop hκ.1
  filter_upwards [eventually_ge_atTop D.S.t₀,hm.eventually he,hm.eventually
    (eventually_ge_atTop t₀),hm.eventually (eventually_ge_atTop (1/D.W D.S.t₀))]
    with T ht hM hs hw
  intro s a n l hf
  have hT := D.physical.t₀_ge.trans ht
  have hp := zero_lt_one.trans_le hT
  have hl : s*T^κ = T := by
    unfold s
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have h' := hM s (hs.trans (Real.rpow_le_rpow_of_exponent_le hT hu))
    (Real.rpow_le_rpow_of_exponent_le hT hu) a n l
  rw [hl,← Real.rpow_mul hp.le κ (-meshExponent D.S d),mul_neg] at h'
  exact (h' (specialize_fit D.physical hκ.1 ht hw hf)).imp_right And.left

end TetrominoDeposition.Shells.Diameter.Data
