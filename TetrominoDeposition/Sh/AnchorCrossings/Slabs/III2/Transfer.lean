/- Le Chen. III.2, Chapter 20. Transfer fixed-window failures through the common law of the
stored clocks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Links
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Read
public import TetrominoDeposition.Shells.GainLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Diameter

def endsMeet (v w K e d z₁ z₂ : ℝ) (X : AxisZ) : Prop :=
  ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
    time a = e → time b = d → |(x : ℝ) - z₁| ≤ w → |(y : ℝ) - z₂| ≤ w →
    Plane.Reach X v a b x y K

lemma visible_ends (v w K e d z₁ z₂ : ℝ) :
    Visible id (endsMeet v w K e d z₁ z₂) := by
  let face := fun (t : ℝ) (i : Bool) => if i then before t else after t
  have fixed (a b : Layer) (x y : ℤ) :
      Visible id (fun X => Plane.Reach X v a b x y K) := by
    let E := fun (_ : AxisZ) (p : History) =>
      p.start = x ∧ p.finish = y ∧ v * (time b - time a) - pay p ≤ K
    have h : Visible id (fun X => ∃ p : History, p.Across (id X) none a b ∧ E X p) := by
      apply visible_path
      intro p hp
      exact Visible.and (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const))
        (Visible.and (Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const))
          (Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const)))
    apply h.congr
    intro X _
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    simp only [E, cost, History.duration, hp.2.1, hp.2.2]
  have vis : Visible id (fun X => ∀ (i j : Bool) (x y : ℤ),
      |(x : ℝ) - z₁| ≤ w → |(y : ℝ) - z₂| ≤ w →
      Plane.Reach X v (face e i) (face d j) x y K) :=
    Visible.all fun i => Visible.all fun j => Visible.all fun x => Visible.all fun y =>
      (Visible.const _).imp ((Visible.const _).imp (fixed _ _ x y))
  apply vis.congr
  intro X _
  have faces {a : Layer} {t : ℝ} (ha : IsLayer none a) (ht : time a = t) :
      ∃ i, a = face t i := by
    rw [IsLayer, ht] at ha
    rcases ha with h|h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
    · exact (h.1 rfl).elim
  constructor
  · intro h a b x y ha hb he hd
    obtain ⟨i,rfl⟩ := faces ha he
    obtain ⟨j,rfl⟩ := faces hb hd
    exact h i j x y
  · intro h i j x y
    exact h _ _ x y (by cases i <;> simp [face,IsLayer,time,before,after])
      (by cases j <;> simp [face,IsLayer,time,before,after])
      (by cases i <;> rfl) (by cases j <;> rfl)

lemma transfer {D C c ν r₁ v : ℝ} {B : ℝ → ℝ}
    {Ω Ψ : Type u} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ψ} [IsProbabilityMeasure Q]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {N' : Ψ → Counts} {M' : Ψ → Cell.Bits}
    (h : MarkedClocks 1 P N M) (h' : MarkedClocks 1 Q N' M')
    (hb : LongJoinWith D C c ν r₁ (P.prod P)
      (Prod.map (Cell.stored N M) (Cell.stored N M)) B v) :
    LongJoinWith D C c ν r₁ (Q.prod Q)
      (Prod.map (Cell.stored N' M') (Cell.stored N' M')) B v := by
  have hf : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have he : P.map (Cell.stored N M) = Q.map (Cell.stored N' M') :=
    ((Cell.input_law h h').comp (Cell.store_meas.comp hf)).map_eq
  have hm := Cell.stored_meas h
  have hm' := Cell.stored_meas h'
  let X := Prod.map (Cell.stored N M) (Cell.stored N M)
  let Y := Prod.map (Cell.stored N' M') (Cell.stored N' M')
  have hl : IdentDistrib X Y (P.prod P) (Q.prod Q) := by
    refine ⟨(hm.prodMap hm).aemeasurable,(hm'.prodMap hm').aemeasurable,?_⟩
    unfold X Y
    rw [← Measure.map_prod_map P P hm hm, ← Measure.map_prod_map Q Q hm' hm', he]
  intro e r L z₁ z₂ hr hL hz
  obtain ⟨A,hA,hrep⟩ := (visible_ends v (B r ^ 2) (C*L*B r) e (e+L*r) z₁ z₂).neg
  refine le_trans (le_of_eq ?_) (hb e r L z₁ z₂ hr hL hz)
  unfold Measure.real
  congr 1
  refine Eq.trans ?_ ((hl.measure_mem_eq hA).symm.trans ?_)
  · apply measure_congr
    filter_upwards [(axis_world h').regular] with ω hω
    exact (hrep (Y ω) hω).symm
  · apply measure_congr
    filter_upwards [(axis_world h).regular] with ω hω
    exact hrep (X ω) hω

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
