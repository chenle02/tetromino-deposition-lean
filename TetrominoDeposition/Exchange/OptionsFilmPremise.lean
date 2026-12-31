/-
Le Chen. The premise of `ManySupply` on films, from S1 on a clock space onto which
pairs of films map with the stored half kept (the space of X11).
-/
module

public import TetrominoDeposition.Exchange.FilmShift
public import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Shells.Variables.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open Shells
open Cell.Chord (Film frames flags)

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
  {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The law of a stored half is the same on films. -/
theorem half_law (hN : MarkedClocks α P N B) (hρ : MarkedClocks α ρ frames flags) :
    P.map (Cell.stored N B) = ρ.map half := by
  obtain ⟨f,hf,he⟩ := Cell.Chord.onto_model hN hρ
  change _ = ρ.map (Cell.stored frames flags)
  rw [← hf.map_eq,Measure.map_map (Cell.stored_meas hρ) hf.measurable]
  refine Measure.map_congr ?_
  filter_upwards [he] with ω hω
  have h1 : frames (f ω) = N ω := congrArg Prod.fst hω
  have h2 : flags (f ω) = B ω := congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hω
  change Cell.stored N B ω = Cell.stored frames flags (f ω)
  simp only [Cell.stored,Function.comp,Cell.clocksOf,h1,h2]

/-- Eight films as four pairs: the first four are the first entries. -/
def rows (z : ((Film × Film) × (Film × Film)) × ((Film × Film) × (Film × Film))) :
    ((Film × Film) × (Film × Film)) × ((Film × Film) × (Film × Film)) :=
  Prod.map Ordered.rearrange Ordered.rearrange (Ordered.rearrange z)

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
/-- S1 passes to films along a law-preserving map of pairs of films which keeps the second
half. The good set is the same, and it need not be measurable. -/
theorem conclusion_films (hN : MarkedClocks α P N B) (hρ : MarkedClocks α ρ frames flags)
    {Φ : Film × Film → Ω} (hΦ : MeasurePreserving Φ (ρ.prod ρ) P)
    (he : ∀ᵐ w ∂ρ.prod ρ, Cell.stored N B (Φ w) = half w.2)
    {S : Variables.Scales} {v d e p : ℝ}
    (h : Variables.Conclusion P (Cell.stored N B) S v d e p) :
    Variables.Conclusion ρ half S v d e p := by
  obtain ⟨r₀,hr₀,H⟩ := h
  refine ⟨r₀,hr₀,fun r h1 h2 => ?_⟩
  obtain ⟨U,G,a1,a2,a3,a4,a5,a6⟩ := H r h1 h2
  rw [half_law hN hρ] at a1 a2 a3 a4
  refine ⟨U,G,a1,a2,a3,a4,fun D hD => ?_,a6⟩
  have hR : MeasurePreserving rows
      (((ρ.prod ρ).prod (ρ.prod ρ)).prod ((ρ.prod ρ).prod (ρ.prod ρ)))
      (((ρ.prod ρ).prod (ρ.prod ρ)).prod ((ρ.prod ρ).prod (ρ.prod ρ))) :=
    ((Cell.pair_rows ρ).prod (Cell.pair_rows ρ)).comp (Cell.pair_rows (ρ.prod ρ))
  have h4 := ((hΦ.prod hΦ).prod (hΦ.prod hΦ)).quasiMeasurePreserving.ae (a5 D hD)
  have k1 := (Measure.quasiMeasurePreserving_fst (μ := (ρ.prod ρ).prod (ρ.prod ρ))
    (ν := (ρ.prod ρ).prod (ρ.prod ρ)))
  have k2 := (Measure.quasiMeasurePreserving_snd (μ := (ρ.prod ρ).prod (ρ.prod ρ))
    (ν := (ρ.prod ρ).prod (ρ.prod ρ)))
  have l1 := (Measure.quasiMeasurePreserving_fst (μ := ρ.prod ρ) (ν := ρ.prod ρ)).ae he
  have l2 := (Measure.quasiMeasurePreserving_snd (μ := ρ.prod ρ) (ν := ρ.prod ρ)).ae he
  have key := hR.quasiMeasurePreserving.ae
    (h4.and ((k1.ae (l1.and l2)).and (k2.ae (l1.and l2))))
  obtain ⟨F,hF⟩ := (Measure.ae_ae_of_ae_prod key).exists
  filter_upwards [hF] with s hs
  obtain ⟨b1,⟨b2,b3⟩,b4,b5⟩ := hs
  have e : Variables.sampled half s = Variables.sampled (Cell.stored N B)
      (Prod.map (Prod.map Φ Φ) (Prod.map Φ Φ) (rows (F,s))) :=
    Prod.ext (Prod.ext b2.symm b3.symm) (Prod.ext b4.symm b5.symm)
  rw [e]
  exact b1

/-- The space of X11: regular axes with the law of two independent halves, and the clocks read
from the second half (`Reads`). S1 there gives S1 on films, the premise of `ManySupply`. -/
theorem clock_films {μ : Measure {X : Cell.AxisZ // RegularAxis X}} [IsProbabilityMeasure μ]
    {N : {X : Cell.AxisZ // RegularAxis X} → Graphical.Counts}
    {B : {X : Cell.AxisZ // RegularAxis X} → Cell.Bits} (hN : MarkedClocks α μ N B)
    (hl : μ.map Subtype.val = (μ.map (Cell.stored N B)).prod (μ.map (Cell.stored N B)))
    (hh : ∀ᵐ X ∂μ, X.1.2 = Cell.stored N B X) (hρ : MarkedClocks α ρ frames flags)
    {S : Variables.Scales} {v d e p : ℝ}
    (h : Variables.Conclusion μ (Cell.stored N B) S v d e p) :
    Variables.Conclusion ρ half S v d e p := by
  classical
  have hp : MeasurePreserving half ρ (μ.map (Cell.stored N B)) :=
    ⟨Cell.stored_meas hρ,(half_law hN hρ).symm⟩
  have : IsProbabilityMeasure (μ.map (Cell.stored N B)) :=
    (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas hN).aemeasurable).mpr inferInstance
  have hq : MeasurePreserving (Prod.map half half) (ρ.prod ρ) (μ.map Subtype.val) :=
    hl ▸ hp.prod hp
  have hreg : ∀ᵐ w ∂ρ.prod ρ, RegularAxis (Prod.map half half w) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Graphical.regular_ae hρ.1),
      Measure.quasiMeasurePreserving_snd.ae (Graphical.regular_ae hρ.1)] with w h1 h2
    exact ⟨_,_,_,_,h1,h2,rfl⟩
  obtain ⟨A,hA,mA,hA'⟩ := hreg.exists_measurable_mem
  obtain ⟨X₀⟩ : Nonempty {X : Cell.AxisZ // RegularAxis X} := μ.nonempty_of_neZero
  let Φ : Film × Film → {X : Cell.AxisZ // RegularAxis X} := fun w =>
    if q : w ∈ A then ⟨Prod.map half half w,hA' w q⟩ else X₀
  have hv : (fun w => (Φ w).1) = A.piecewise (Prod.map half half) fun _ => X₀.1 := by
    funext w
    by_cases q : w ∈ A <;> simp [Φ,q]
  have mΦ : Measurable Φ := by
    refine Measurable.subtype_mk (p := RegularAxis) (f := fun w => (Φ w).1)
      (h := fun w => (Φ w).2) ?_
    rw [hv]
    exact hq.measurable.piecewise mA measurable_const
  have e₀ : ∀ᵐ w ∂ρ.prod ρ, (Φ w).1 = Prod.map half half w := by
    filter_upwards [hA] with w hw
    simp [Φ,hw]
  have hΦ : MeasurePreserving Φ (ρ.prod ρ) μ := by
    refine ⟨mΦ,Measure.ext fun E hE => ?_⟩
    obtain ⟨D,hD,rfl⟩ := hE
    rw [Measure.map_apply mΦ (measurable_subtypeVal hD),
      ← Measure.map_apply measurable_subtypeVal hD,← hq.measure_preimage hD.nullMeasurableSet]
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [e₀] with w hw
    change (Φ w).1 ∈ D ↔ Prod.map half half w ∈ D
    rw [hw]
  refine conclusion_films hN hρ hΦ ?_ h
  filter_upwards [e₀,hΦ.quasiMeasurePreserving.ae hh] with w h1 h2
  rw [← h2,h1]
  rfl

end TetrominoDeposition.Exchange
