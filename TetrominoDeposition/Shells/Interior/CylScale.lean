/-
Le Chen. Uniform slack at the full scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylThreshold
public import TetrominoDeposition.Shells.Interior.ExitScale
public import TetrominoDeposition.Shells.Diameter.SpecializeLayers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma cyl_scale (he : ExteriorTest D.μ) (hc : PairControl D.law D.read D.S D.v)
    (hf : CloseLimit D.μ D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    {A d δ H : ℝ} {n : ℕ} (hn : 0 < n) (hd : d < A) (hδ : 0 < δ) (hH : 0 < H) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ T : ℝ in atTop, ∃ h : ℝ, h ≤ H*D.W T ∧
      ∀ a s : ℝ, Slice a T s (T/n) → ∀ y : ℤ,
      ∀ m : ℕ, ∀ e : Fin m → ℤ × ℤ, ∀ r : Fin m → ℝ,
        D.law.real {ω | SliceFail a T y (A*D.W T) ((A-d)*D.W T) (σ*D.B T)
          s (T/n) h e r (D.read ω)} ≤ 3*δ := by
  let K := max 1 ((A-d)*n)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨η,ρ,hη,hρ,hρ',hz⟩ := cyl_threshold D he hc hf hl hK hδ hH
  refine ⟨η*((n:ℝ)^(-(1:ℝ)/2)),by positivity,?_⟩
  filter_upwards [(exit_div hn).eventually hz,(exit_div hn).eventually
    (eventually_ge_atTop D.S.t₀)] with T h ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hT,hB⟩ := specialize_slack D.physical hn' ht
  have hl₀ := div_pos hT (by positivity : (0:ℝ) < n)
  have ht' := div_le_self hT.le hn'
  have hw := power_width_linear D.physical ht ht'
  rw [div_div_cancel₀ hT.ne'] at hw
  have hp := power_width_pos D.physical hl₀
  have h₁ : (A-d)*D.W T ≤ K*D.W (T/n) := by
    refine (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hd.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  have h₂ := mul_le_mul_of_nonneg_left hB hη.le
  rw [← mul_assoc] at h₂
  refine ⟨ρ*D.W (T/n),mul_le_mul hρ' (power_width_mono D.physical hl₀ ht') hp.le hH.le,?_⟩
  intro a s hs y m e r
  exact h a T s hs y _ _ _ h₁ h₂ m e r

end TetrominoDeposition.Shells.Interior
