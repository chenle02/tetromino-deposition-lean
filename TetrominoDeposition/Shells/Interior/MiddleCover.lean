/-
Le Chen. Choose the covering number before the interval width. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleBound
public import TetrominoDeposition.Shells.Interior.Cheap
public import TetrominoDeposition.Shells.Interior.MiddleScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data power_width_pos site_finite)

variable {Ω : Type*} [MeasurableSpace Ω]

lemma middle_cover (D : Data Ω) (hf : BandFlow) (ht : CrossingTransfer D.μ D.v)
    (hq : Quiet D) (hp : PairControl D.law D.read D.S D.v)
    (hu : Force D.law D.read D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K) :
    Cover D.μ D.S := by
  intro K hK δ hδ
  have he : 0 < δ/4 := by positivity
  obtain ⟨C,hC,h₁⟩ := band_control D hp K _ hK he
  obtain ⟨k,hk,h₂⟩ := cheap D hf ht hu hq C hC _ he
  refine ⟨2*k*k,fun h hh => ?_⟩
  have hε : 0 < δ/4/(2*(k:ℝ)*k) := by positivity
  obtain ⟨b₀,hb₀,h₃⟩ := middle_scale D hl C h _ hC hh hε
  refine ⟨min b₀ 1,lt_min hb₀ zero_lt_one,?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop (0:ℝ)] with t hc hr hn ht b hb a y
  have hB := (D.physical.pos t ht).le
  have hb₁ := mul_le_mul_of_nonneg_right (hb.2.trans (min_le_left _ _)) hB
  have hb₂ := mul_le_of_le_one_left hB (hb.2.trans (min_le_right _ _))
  have h' := mul_pos hh (power_width_pos D.physical ht)
  have H := middle_bound D hk ht (site_finite _ _) he h' le_rfl hb₂
    (hc a y) (fun u => hr u y) (fun m f hfit =>
      D.uniform_wide (hn _ y m f hfit) hb₁ le_rfl hε.le le_rfl)
  rw [show 4*(δ/4) = δ by ring] at H
  exact H

end TetrominoDeposition.Shells.Interior
