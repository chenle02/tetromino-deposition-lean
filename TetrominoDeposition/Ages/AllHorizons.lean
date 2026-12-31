/-
Le Chen. A single cap for all horizon exponents. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonSteer
public import TetrominoDeposition.Ages.HorizonMultiplier
public import TetrominoDeposition.Ages.CutEnvelope
public import TetrominoDeposition.Ages.CompareGradient

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

theorem all_horizons {α : unitInterval} {a γ : ℝ} (hα : 0 < (α:ℝ))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : AgeInput.{v} α a γ) :
    ∃ cap ∈ Ioo (0:ℝ) a, AllHorizons.{v} α a cap := by
  obtain ⟨cap,hcap,k,K,hk,hK,hf⟩ := horizon_choices hα ha hi
  refine ⟨cap,hcap,?_⟩
  intro θ hθ
  obtain ⟨W,hW,hw⟩ := horizon_steer ha hi hk hK hcap hf hθ
  obtain ⟨L,hL,hl⟩ := horizon_multiplier hi ha hcap hk hW hθ
  have hL' : 1 ≤ L := one_le_two.trans hL
  obtain ⟨F,_,hc⟩ := cut_envelope hi ha hcap hk hW hθ hL'
  obtain ⟨G,_,hg⟩ := compare_gradient hi ha hcap hk hW hθ hL'
  obtain ⟨_,_,C,_,_,hs⟩ := hi.1
  obtain ⟨_,_,_,_,hv⟩ := hi.2
  let R := max W (max L (max (1+C) (max F G)))
  have hr : W ≤ R := le_max_left _ _
  obtain ⟨hr',hr''⟩ := max_le_iff.mp
    (show max L (max (1+C) (max F G)) ≤ R from le_max_right _ _)
  obtain ⟨he,hfg⟩ := max_le_iff.mp hr''
  obtain ⟨hF,hG⟩ := max_le_iff.mp hfg
  refine ⟨k,R,hk,hW.trans_le hr,?_⟩
  intro Ω _ X hx u hu
  have hs' := (hs Ω X hx).2.2
  have hv' := (hv Ω X hx).2.1
  refine ⟨?_,cap_inactive hs' hv' hu hcap hθ.2⟩
  intro T hT
  have ho := hw W le_rfl Ω X hx u hu T
  have hm := hl Ω X hx hu hT ho
  refine ⟨envelope_lower hs' hu hT,(envelope_upper hs' hu hT hθ.2).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)),hw R hr Ω X hx u hu T,
    hm R hr',?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le hT
  have hh : 0 < X.slope u θ cap T :=
    cutoff_pos hv' hcap.1 ht' (envelope_pos hs' hu hT) u
  exact ⟨(hc Ω X hx hu hT ho (hm L le_rfl) t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF
      (Real.rpow_nonneg ht'.le _)) (add_nonneg zero_le_one (X.fluct_nonneg t u))),
    (hg Ω X hx hu hT ho (hm L le_rfl) t ht).trans (mul_le_mul_of_nonneg_right hG hh.le)⟩

end Diagram

end TetrominoDeposition.Ages
