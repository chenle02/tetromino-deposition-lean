/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofMiddlePlace.lean
for square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Stacking
public import TetrominoDeposition.Shells.Costs.MiddlePlace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

open Cell.Chord Shells.Costs Diameter PassageAgreement

lemma place_stack (shift : AxisShift.{u}) {ρ : Measure Film}
    [IsProbabilityMeasure ρ] (hm : MarkedClocks 1 ρ frames flags)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hc : MarkedClocks 1 P N M)
    (w : ℝ) (t : Time) (n : ℕ) (a : ℝ) (x : ℤ) (J : ℤ → ℝ → Prop) :
    (P.prod P).real {ω | ¬ ∃ (d : ℤ) (c : ℝ), J d c ∧
      Plane.Reach (Prod.map (Cell.stored N M) (Cell.stored N M) ω) w (before (a-n*t)) (before a)
        x (x+d) c} ≤ ρ.real {f | ¬ ∃ (d : ℤ) (c : ℝ), J d c ∧ Stacked w t n f 0 d c} := by
  obtain ⟨g,hg,hgood⟩ := Tilted.onto_axis shift hm hc a
  refine HistoryJoin.pull_bad ((roll_mp hm (-x)).comp hg) ?_
  filter_upwards [hgood] with ω hω hbad hcon
  obtain ⟨-,h,hL⟩ := hω
  obtain ⟨d,c,hJ,p,hp,hs,hd,hw⟩ := hcon
  refine hbad ⟨d,c,hJ,?_⟩
  have hp' := twin_roll x hp
  have e₀ : roll x ((roll (-x) ∘ g) ω) = g ω := by
    change roll x (roll (-x) (g ω)) = _
    rw [roll_sum]
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [roll,Graphical.shift,Graphical.shiftMarks]
  rw [e₀] at hp'
  have hT : (0:ℝ) ≤ n*t := by positivity
  have hX : ∀ s ∈ Ico (0:ℝ) (n*t), ∀ z, Launch (twin (g ω)) (-(n*t)+s) z ↔
      Launch (Prod.map (Cell.stored N M) (Cell.stored N M) ω) (a-n*t+s) z := by
    intro s hs z
    have h₀ : -(n*t)+s < 0 := by linarith [hs.2]
    have h₁ := hL _ h₀.ne z
    rw [show -(n*t)+s+a = a-n*t+s by ring] at h₁
    refine Iff.trans ?_ h₁
    have hn : ¬ 0 < -(n*t)+s := not_lt.mpr h₀.le
    unfold Launch
    rw [ite_eq_right hn,ite_eq_right hn]
    exact Iff.rfl
  obtain ⟨q,hq,a₁,a₂,-,a₃,a₄⟩ := paid_shift _ _ _ _ _ hT hX _ hp'
  have a₁ : q.start = x := by
    rw [a₁]; change p.start - -x = x; rw [hs]; ring
  have hd' : p.finish = d := by
    rw [History.displacement,hs,sub_zero] at hd; exact hd
  refine ⟨q,?_,a₁,?_,?_⟩
  · have := hq
    unfold Diameter.panel at this
    rwa [sub_add_cancel] at this
  · rw [a₂,Interior.shift_finish,hd']; ring
  · rw [← hw,III2.cost,III2.cost,a₃,a₄,shift_pay]
    exact le_rfl

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
