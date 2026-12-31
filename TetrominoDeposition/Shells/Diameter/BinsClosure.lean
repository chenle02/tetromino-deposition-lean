/-
Le Chen. Proof of H04, `PhysicalBins`: `Bins` on every panel, from the tail on (-t,0) and the
two changes of origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinsTarget
public import TetrominoDeposition.Shells.Diameter.BinsTail
public import TetrominoDeposition.Shells.Diameter.BinsCanonical
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.PanelShift.Closure

public section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Graphical (Counts Time)
open Variables (Scales)

universe u

theorem physicalBins : PhysicalBins.{u} := by
  intro L α hα Ω _ P _ N B hm h S v hS t₀ C c hC hc hI
  have hs : Measurable h := Cell.stored_meas hm
  have hf : Measurable (Prod.map h h) := hs.prodMap hs
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map h h w) :=
    (L.2.2 α hα Ω P N B hm).mono fun _ k => k.1
  have h1 := hS.t₀_ge
  have M : PanelShift := panelShift
  refine bins_of_tail (t₁ := max S.t₀ t₀) (C := C) (s := c/2) M hf hr hC (by positivity)
    (le_max_left _ _) (by linarith [le_max_left S.t₀ t₀]) fun t ht a z n => ?_
  have ht0 : 0 < t := by linarith [le_max_left S.t₀ t₀]
  have hB := hS.pos t ht0
  obtain ⟨K, -, hK, hP⟩ := axisShift.{u}
  have mp := (hP α Ω P N B hm (a+t) 0).1
  obtain ⟨A, hA⟩ := excess_reader (S.B t) (v 0) (S.W t) (-t) t z (n+1)
  have hmu : (P.prod P).map (Prod.map h h) = (P.map h).prod (P.map h) :=
    (Measure.map_prod_map P P hs hs).symm
  have e1 : {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (fun w => K (a+t) 0 (Prod.map h h w)) ⁻¹' A := by
    filter_upwards [hr] with w hw
    have hk := hK (a+t) 0 _ hw
    refine Iff.trans ?_ (hA.2 _ hk.1).symm
    refine excess_iff M ht0.le fun r hr z => ?_
    obtain ⟨i, e⟩ := z
    have := hk.2 (-t+r) i e
    rw [add_zero, show -t + r + (a+t) = a + r by ring] at this
    rw [this]
    exact ⟨fun q => ⟨by linarith [hr.2], q⟩, fun q => q.2⟩
  have e2 : {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} =ᵐ[P.prod P]
      (Prod.map h h) ⁻¹' A := by
    filter_upwards [hr] with w hw
    exact (hA.2 _ hw).symm
  have e : (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) a t z (n+1) (Prod.map h h w)} =
      (P.prod P).real {w | Excess (S.B t) (v 0) (S.W t) (-t) t z (n+1) (Prod.map h h w)} := by
    rw [measureReal_congr e1, measureReal_congr e2, measureReal_def, measureReal_def,
      ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
      Measure.map_apply hf (mp.measurable hA.1)]
    rfl
  rw [e, show 2*(c/2)*((n:ℝ)+1) = c*(n+1) by ring]
  exact canonical_tail L.1 hm hI (t := ⟨t, ht0.le⟩) ((le_max_right _ _).trans ht) hB z
    (by linarith [n.cast_nonneg (α := ℝ)])

end TetrominoDeposition.Shells.Diameter
