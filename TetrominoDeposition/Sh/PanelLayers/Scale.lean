/-
Le Chen. Square V.3 Chapter 20. First fix M, then take T large. Adapted from
Shells.Diameter.SpecializeLayers.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.Layer
public import TetrominoDeposition.Shells.Diameter.SpecializeLayers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.PanelLayers
open Graphical Shells
open Variables (Scales)
open Diameter (meshExponent mesh_pos power_width_pos specialize_slack)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d s₀ C K ρ δ : ℝ}

def Center (P : Measure Ω) (N : Ω → Counts) (T W b w ε : ℝ) : Prop :=
  ∀ a : ℝ, a+T ≤ 0 → ∀ m : ℕ, ∀ l : Fin m → ℤ × ℤ,
    (∀ i, |((l i).1:ℝ)| ≤ W ∧ |((l i).2:ℝ)| ≤ W) → ∀ r,
    P.real {ω | AnchorPanel.Wide (N ω) a T b w l r} ≤ ε

lemma scale (hs : S.Physical g) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4)))
    (ht : S.t₀ ≤ s₀) (hc : 0 < C) (hρ : 0 < ρ) (hδ : 0 < δ)
    (est : ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, s₀ ≤ s → M ≤ s →
      Center P N (s*M) (K*S.W (s*M)) (S.B s)
        (M^(-meshExponent S d)*S.W (s*M)) (C*M^(-meshExponent S d))) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      0 < T ∧ Center P N T (K*S.W T) ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) δ := by
  have hm := (tendsto_rpow_neg_atTop (mesh_pos hs hd).1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually est,eventually_ge_atTop 1,
    hm.eventually (Iic_mem_nhds hρ),hm.eventually (Iic_mem_nhds (div_pos hδ hc))]
    with M hM h₁ hw hp
  have h₂ : 1 ≤ (M:ℝ) := by exact_mod_cast h₁
  have hm₀ := zero_lt_one.trans_le h₂
  filter_upwards [eventually_ge_atTop (max s₀ (M:ℝ)*M)] with T hT
  obtain ⟨hl,hu⟩ := max_le_iff.mp ((le_div_iff₀ hm₀).mpr hT)
  obtain ⟨hT',hb⟩ := specialize_slack hs h₂ (ht.trans hl)
  have he := hM _ hl hu
  rw [div_mul_cancel₀ _ hm₀.ne'] at he
  refine ⟨hT',?_⟩
  intro a ha m l hf r
  have h₃ : (M:ℝ)^(-meshExponent S d)*S.W T ≤ ρ*S.W T :=
    mul_le_mul_of_nonneg_right hw (power_width_pos hs hT').le
  refine (measureReal_mono ?_).trans ((he a ha m l hf r).trans ?_)
  · exact fun _ => wide_mono hb h₃
  · rw [mul_comm C]
    exact (le_div_iff₀ hc).mp hp

end TetrominoDeposition.Sh.PanelLayers
