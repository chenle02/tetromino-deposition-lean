/-
Le Chen. Choosing a diameter allowance and then a slack. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylChance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

/-- First choose the diameter allowance with the close-pair estimate.
Only then choose the slack giving this diameter. -/
lemma cyl_threshold (he : ExteriorTest D.μ) (hc : PairControl D.law D.read D.S D.v)
    (hf : CloseLimit D.μ D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    {K δ H : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hH : 0 < H) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ ≤ H ∧
      ∀ᶠ l : ℝ in atTop, ∀ a T s : ℝ, Slice a T s l → ∀ y : ℤ, ∀ W w b : ℝ,
        w ≤ K*D.W l → b ≤ η*D.B l → ∀ m : ℕ, ∀ e : Fin m → ℤ × ℤ, ∀ r : Fin m → ℝ,
          D.law.real {ω | SliceFail a T y W w b s l (ρ*D.W l) e r (D.read ω)} ≤ 3*δ := by
  obtain ⟨R,_,hr⟩ := hc K hK δ hδ
  obtain ⟨ρ₀,hρ₀,hρ⟩ := hf (max K R) (hK.trans (le_max_left _ _)) δ hδ
  let ρ := min H ρ₀
  have hp : 0 < ρ := lt_min hH hρ₀
  obtain ⟨M,hM,hg⟩ := ((eventually_gt_atTop 0).and (hl K hK ρ δ hp hδ)).exists
  let x := (M:ℝ)^(-(1:ℝ)/2)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨min 1 x,ρ,lt_min zero_lt_one hx,hp,min_le_left _ _,?_⟩
  filter_upwards [hr,hρ ρ ⟨hp,min_le_right _ _⟩,hg] with l hcost hclose hwide
  intro a T s hs y W w b hw hb m e r
  have hB := D.physical.pos _ hs.pos
  have h₁ := hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le)
  rw [one_mul] at h₁
  have h₂ := hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
  refine cyl_chance D he hs hw h₁ hδ.le h₂ ?_ (hcost s y) (hclose s y) e r
  intro n f hh
  exact hwide s y n f (fun i => ⟨le_trans (hh i).1 hw,le_trans (hh i).2 hw⟩)

end TetrominoDeposition.Shells.Interior
