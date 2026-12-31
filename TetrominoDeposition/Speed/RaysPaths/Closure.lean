/-
Le Chen. A winning route in a strip on a measurable subevent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Safety
public import TetrominoDeposition.Speed.RaysPaths.Winner
public import TetrominoDeposition.Speed.RaysPaths.Unbounded

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed
open Graphical Cell Ages AffineTails RaysPaths

/-- Conditional on the two affine tails. No selection of a random maximizing
path is required, and the event of all good cuts need not be measurable. -/
theorem affinePaths.{v} : AffinePaths.{v} := by
  intro tails Ω _ X l r u ν h w
  obtain ⟨nn,cc,oo⟩ := affineMean_props X.pos X.clocks (u/X.d)
  refine ⟨nn,cc,mean_unbounded X.clocks X.pos (u/X.d),oo,?_⟩
  obtain ⟨hh,hh',hv⟩ := physical_piece w
  obtain ⟨A,M,hsafe⟩ := safety X tails hh hh' hv
  let R := RaysPaths.radius X (u/X.d) ((X.α:ℝ)*ν) (h/X.d) A M
  let C := max 1 (max (X.d*A) R)
  have hC : 1 ≤ C := le_max_left _ _
  have hA : X.d*A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hR : R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  have ht : Tendsto (fun T : ℝ => T/(X.α:ℝ)) atTop atTop := tendsto_id.atTop_div_const X.pos
  filter_upwards [ht.eventually hsafe,eventually_ge_atTop (0:ℝ)] with T hs hT
  obtain ⟨hD,hθ⟩ := hs (X.physical T) (Real.coe_toNNReal _ (div_nonneg hT X.pos.le))
  intro θ hθ'
  let U := badCuts X (u/X.d) ((X.α:ℝ)*ν) (θ/X.d) (h/X.d) (Rays.D X u T) A M (X.physical T)
  have hmeas := measurableSet_toMeasurable X.law U
  refine ⟨(toMeasurable X.law U)ᶜ,hmeas.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hmeas]
    have hu : X.law.real (toMeasurable X.law U) = X.law.real U := by
      rw [measureReal_def,measureReal_def,measure_toMeasurable]
    rw [hu]
    linarith only [show X.law.real U ≤ 1/2 from hθ _ (physical_offset w hθ')]
  · filter_upwards [search_event X.clocks.1] with ω hω
    intro hin
    have hoff : ω ∉ U := fun hw => hin (subset_toMeasurable X.law U hw)
    exact winning_route w hθ' hT hω.1 hω.2 hD hA hR
      (fun he => hoff (.inl (.inl he))) (fun he => hoff (.inl (.inr he)))
      (le_of_not_gt fun he => hoff (.inr he))

end TetrominoDeposition.Speed
