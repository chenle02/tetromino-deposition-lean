/-
Le Chen. Meetings and diameter in the cylinder. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylScale
public import TetrominoDeposition.Shells.Interior.CylTotal
public import TetrominoDeposition.Shells.Interior.CylPriced
public import TetrominoDeposition.Shells.Interior.ExitAll

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Interior meetings and layerwise diameter, simultaneously for each
fixed priced problem, with one tolerance for all prices. -/
theorem inside (D : Data Ω) (hq : Quiet D) (he : ExteriorTest D.μ)
    (hp : PairControl D.law D.read D.S D.v) (hc : Costs D.law D.read D.S D.vel)
    (hf : CloseLimit D.μ D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K) :
    Inside D.μ D.S := by
  intro A d β ξ H hd hA hβ hξ hH
  have h₀ := hβ.1
  have ht : ∀ᶠ n : ℕ in atTop, 2/β < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have hx := exit_all D hq hc hd hA (show 0 < ξ/4 by positivity)
  obtain ⟨n,hn,hn',hg⟩ := ((eventually_gt_atTop 0).and (ht.and hx)).exists
  let δ := ξ/(4*n)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨σ,hσ,hw⟩ := cyl_scale D he hp hf hl hn hA hδ hH
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hg,hw,eventually_gt_atTop 0] with T hex hT ht'
  obtain ⟨h,hh,hpiece⟩ := hT
  have hpos : 0 < T/n := by positivity
  have hlen : n*(T/n) = T := mul_div_cancel₀ T (by positivity)
  have hb : 2*(T/n) < β*T := by
    have hu := (div_lt_iff₀ h₀).mp hn'
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < n)]
    linarith only [mul_lt_mul_of_pos_right hu ht']
  have hsum : ξ/4 + n*(3*δ) ≤ ξ := by
    unfold δ
    apply le_of_eq
    field_simp
    ring
  intro a y m e
  apply cyl_priced D (mul_pos h₀ ht') hξ.le
  intro r
  exact cyl_total D hpos hlen hn hb hh hsum (hex a y)
    (fun i => hpiece a _ (edge_slice a hpos hlen i) y m e r)

end TetrominoDeposition.Shells.Interior
