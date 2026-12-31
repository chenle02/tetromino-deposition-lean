/-
Le Chen. `UniformBias` from `UniformJoinDeficit`. Book, first part of the proof of
P:power-chord. The iteration is `Cell.BiasBound.iterate`.
-/
module

public import TetrominoDeposition.Mix.SpeedTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Cell.BiasBoundClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell.Chord Graphical

universe v

lemma root_linear {s : ℝ} (hs : 1 ≤ s) : √(s * Real.log (2 + s)) ≤ 2 * s := by
  have hl : Real.log (2 + s) ≤ 1 + s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + s by linarith)
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  nlinarith

theorem bias_of_join (hj : UniformJoinDeficit.{v}) : UniformBias.{v} := by
  intro b hb
  obtain ⟨η,hη,hη',H₁,hj⟩ := hj b hb
  obtain ⟨C,hC,hd⟩ := deficit_bounds.{v} b hb
  refine ⟨max H₁ 204000,fun H hH => ?_⟩
  obtain ⟨T₀,hT₀,hj⟩ := hj H ((le_max_left _ _).trans hH)
  have hh : 204000 ≤ (H:ℝ) := by exact_mod_cast (le_max_right _ _).trans hH
  refine ⟨T₀,hT₀,?_⟩
  intro S _ X a ha T hT K ζ hz hz' h hK u hu
  have hP : h.Valid := powers_valid hh hK.1 hz hz'
  have hδ : h.δ + h.ε ≤ 1/14 := by
    have hs := delta_small (K:=K) (ζ:=ζ) hh
    have hs' : h.ε = h.δ/8 := rfl
    linarith only [hs,hs']
  obtain ⟨hv,-,hs,-⟩ := sticky_speed X
  have he := fun x => (hs x).1
  have hub : |u| ≤ b := hu.le.trans ha.2.1
  let r : Time := ⟨2-η,by linarith only [hη']⟩
  let X₀ : Time := ⟨T₀,zero_le_one.trans hT₀⟩
  have hr : 1 ≤ r := show (1:ℝ) ≤ 2-η by linarith only [hη']
  have hr' : (r:ℝ) < 2 := show 2-η < 2 by linarith only [hη]
  have h₁ : ∀ t : Time, X₀ ≤ t → T₀ ≤ (t:ℝ) := fun t ht => ht
  refine Cell.BiasBound.iterate (D := fun t => deficit X t u)
    (S := fun t => heightScale h X.speed a u t 1) (r:=r) (X:=X₀) (B:=2*C) hr hr' ?_ ?_ ?_ ?_
    ⟨T,zero_le_one.trans (hT₀.trans hT)⟩ hT
  · intro t ht
    simp only [NNReal.coe_mul]
    exact hj S X a ha t (h₁ t ht) K ζ hz hz' hK u hu
  · intro t ht
    simp only [NNReal.coe_mul]
    exact Cell.BiasBound.scale_step hP hδ hv he hu (hT₀.trans (h₁ t ht)) hr hr'
  · exact fun t ht => zero_le_one.trans
      (scale_solution hP hv he hu (hT₀.trans (h₁ t ht)) le_rfl).1
  · intro t ht
    have h1 := hT₀.trans (h₁ t ht)
    refine ((hd S X t u hub).2 h1).trans ?_
    exact (mul_le_mul_of_nonneg_left (root_linear h1) hC.le).trans_eq (by ring)

end TetrominoDeposition.Mix
