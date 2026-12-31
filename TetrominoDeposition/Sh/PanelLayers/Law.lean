/-
Le Chen. Square V.3 Chapter 20. Transfer the fixed-price bound from one realization to all
count clocks. Only a measurable reading on good records is used in the change of law.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.Read
public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelLayers
open Graphical Shells

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : Ω → Counts} {N' : Ω' → Counts}

lemma same_wide (hN : Clocks P N) (hN' : Clocks Q N')
    {m : ℕ} (a T b w : ℝ) (l : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :
    P.real {ω | AnchorPanel.Wide (N ω) a T b w l r} =
      Q.real {ω | AnchorPanel.Wide (N' ω) a T b w l r} := by
  obtain ⟨E,hE,he⟩ := read_wide a T b w l
  let A := {n : Counts | (r,n) ∈ E}
  have ha : MeasurableSet A := (measurable_const.prodMk measurable_id) hE
  have hi := (Cell.input_law (Anchor.full_marked hN)
    (Anchor.full_marked hN')).comp measurable_fst
  have hl : P.map N = Q.map N' := hi.map_eq
  unfold Measure.real
  congr 1
  calc
    _ = P (N ⁻¹' A) := measure_congr (((depth_and_good hN).2).mono
      fun _ h => (he _ h r).symm)
    _ = Q (N' ⁻¹' A) := by rw [← Measure.map_apply hN.1 ha,hl,Measure.map_apply hN'.1 ha]
    _ = Q {ω | AnchorPanel.Wide (N' ω) a T b w l r} := measure_congr (((depth_and_good hN').2).mono fun _ h => he _ h r)

lemma sample_bound {E : Set Ω} {F : Set (Ω × Ω)} {δ : ℝ}
    (h : ∀ ω : Ω × Ω, ω.2 ∈ E → ω ∈ F) (hf : (P.prod P).real F ≤ δ) :
    P.real E ≤ δ := by
  have ha := measureReal_mono (μ := P.prod P) (s₁ := (univ : Set Ω) ×ˢ E)
    (s₂ := F) (fun ω hw => h ω hw.2)
  simpa only [Measure.real,Measure.prod_prod,measure_univ,one_mul] using ha.trans hf

end TetrominoDeposition.Sh.PanelLayers
