/-
Le Chen. L:tt-long-join on the axis with constants chosen before the probability space.
All samples are mapped to one model of the clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoin.Closure
public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ RecordZ)
open Graphical (Counts Time regular)
open HistoryJoin PassageAgreement

universe u

/-- The estimate of `LongJoin` with its constants displayed. -/
def LongJoinWith {Ω : Type*} [MeasurableSpace Ω] (D C c ν r₁ : ℝ) (P : Measure Ω)
    (f : Ω → AxisZ) (B : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ e r M z₁ z₂ : ℝ, r₁ ≤ r → 1 ≤ M → |z₁ - z₂| ≤ D * M * B r ^ 2 →
    P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      time a = e → time b = e + M * r →
      |(x:ℝ) - z₁| ≤ B r ^ 2 → |(y:ℝ) - z₂| ≤ B r ^ 2 →
      Connected (f w) v a b x y (C * M * B r)} ≤ C * Real.exp (-(c * M^ν))

/-- Every sample maps onto a given model, from every origin. -/
lemma onto_axis (shift : AxisShift.{u}) {α : unitInterval} {ρ : Measure Cell.Chord.Film}
    [IsProbabilityMeasure ρ] (hm : MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hc : MarkedClocks α P N M) (a : ℝ) :
    ∃ g : Ω × Ω → Cell.Chord.Film, MeasurePreserving g (P.prod P) ρ ∧
      ∀ᵐ w ∂P.prod P, regular (Cell.Chord.frames (g w)) ∧ ∃ h : RecordZ, ∀ t : ℝ, t ≠ 0 → ∀ z,
        Launch (axis (Cell.Chord.frames (g w)) (Cell.Chord.flags (g w)) h) t z ↔
          Launch (Prod.map (Cell.stored N M) (Cell.stored N M) w) (t+a) z := by
  obtain ⟨C,_,hC,hl⟩ := shift
  obtain ⟨h₁,h₂⟩ := moved_clocks hc ((hl α Ω P N M hc a 0).1) (fun X hX => (hC a 0 X hX).1)
  obtain ⟨g,hg,ht⟩ := Cell.Chord.onto_model h₁ hm
  refine ⟨g,hg,?_⟩
  filter_upwards [h₂,ht,AxisShift.quiet_pair hc 0] with w hw hw' hq
  have e₁ : Cell.Chord.frames (g w) = _ := congrArg Prod.fst hw'
  have e₂ : Cell.Chord.flags (g w) = _ :=
    congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hw'
  rw [e₁,e₂]
  refine ⟨hw.1,(C a 0 (Prod.map (Cell.stored N M) (Cell.stored N M) w)).1,fun t h₀ z => ?_⟩
  have hz := (hC a 0 _ hq.1).2 t z.1 z.2
  rw [add_zero] at hz
  refine Iff.trans (iff_of_eq (congrArg (fun X => Launch X t z) hw.2.symm)) (hz.trans ?_)
  exact and_iff_right h₀

theorem long_join (shift : AxisShift.{u}) (joins : Ring.Joins.{u}) {α : unitInterval}
    (hα : 0 < (α:ℝ)) {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ring.Join.Ratios B t₀ a b R)
    {v : ℝ → ℝ} (hv : Cell.CommonVelocityOn.{u} α v)
    (hd : Ring.Join.Directions.{u} α (v 0) B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        LongJoinWith D C c ν r₁ (P.prod P)
          (Prod.map (Cell.stored N M) (Cell.stored N M)) B (v 0) := by
  by_cases hex : ∃ (ρ : Measure Cell.Chord.Film) (_ : IsProbabilityMeasure ρ),
      MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags
  swap
  · refine ⟨1,1,1,1,one_pos,one_pos,one_pos,fun Ω _ P _ N M hc => ?_⟩
    obtain ⟨ρ,hρ,hm,_⟩ := Cell.Chord.build_model hc
    exact absurd ⟨ρ,hρ,hm⟩ hex
  obtain ⟨ρ,hρ,hm⟩ := hex
  have hup : MeasurePreserving (ULift.up.{u} : Cell.Chord.Film → _) ρ (ρ.map ULift.up) :=
    ⟨measurable_up,rfl⟩
  have hprob : IsProbabilityMeasure (ρ.map (ULift.up.{u} : Cell.Chord.Film → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hρ
  have hdown : MeasurePreserving (ULift.down.{u} : _ → Cell.Chord.Film) (ρ.map ULift.up) ρ := by
    refine ⟨measurable_down,?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hmu := Ring.Join.pull_marked hm hdown
  have hj := joins α hα B t₀ a b R hR (ULift.{u} Cell.Chord.Film) (ρ.map ULift.up)
    (Cell.Chord.frames ∘ ULift.down) (Cell.Chord.flags ∘ ULift.down) hmu
  dsimp only at hj
  rw [hv _ _ _ _ hmu] at hj
  obtain ⟨-,-,hlong⟩ := hj hd
  obtain ⟨C,c,ν,r₁,hC,hc₀,hν,hp⟩ := hlong D hD
  refine ⟨C,c,ν,max r₁ 1,hC,hc₀,hν,fun Ω _ P _ N M hc e r M' z₁ z₂ hr hM hz => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_right _ _).trans hr
  have hMr : 0 < M'*r := by positivity
  obtain ⟨g,hg,hgood⟩ := onto_axis shift hm hc (e+M'*r+1)
  refine (pull_bad (hup.comp hg) ?_).trans (hp r M' 1 z₂ z₁ ((le_max_left _ _).trans hr) hM
    (by rwa [abs_sub_comm]))
  filter_upwards [hgood] with w hw hbad hcon
  obtain ⟨hn,l,hL⟩ := hw
  refine hbad fun c d x y hc hd h₂ h₃ hx hy => ?_
  let q : Time := ⟨1+M'*r,by linarith⟩
  exact place hn hL one_pos
    (by change (1:ℝ) < 1+M'*r; linarith) hc hd
    (by change time c = e+M'*r+1-(1+M'*r); rw [h₂]; ring)
    (by change time d = e+M'*r+1-(1:ℝ); rw [h₃]; ring)
    (hcon q x y (by change 1+M'*r = ((1:Time):ℝ)+M'*r; simp) hx hy)

end TetrominoDeposition.Shells.Tilted
