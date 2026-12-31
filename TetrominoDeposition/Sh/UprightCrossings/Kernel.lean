/-
Le Chen. T:sh-order, I13e–g. D3. Single kernel for both line counts, independent of the
lines. Book, Chapter 20. Adapts Sh.AnchorCrossings.Kernel.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Selection
public import TetrominoDeposition.Sh.UprightCrossings.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
  {Φ : ℝ → ℝ → ℝ} {q C δ M u : ℝ} {k : ℕ}

namespace Ready

lemma kernel (r : p.Ready μ g Φ q C k δ M u) {e H σ η Z : ℝ}
    (hη : 0 < η) (hu : u = Lines.load (loadFactor p.D p.d C η) p.K)
    (w : p.Trials μ M ν) (he : 0 < e) (win : p.Wins r.an.c δ e H σ)
    (hz : p.prices M ≤ Z) (hc : 2*p.choices.card ≤ Z) : p.basic μ δ e H η σ Z := by
  let : MeasurableSpace (Finset p.Idx) := ⊤
  let : MeasurableSingletonClass (Finset p.Idx) := ⟨fun _ => trivial⟩
  let ρ := Measure.pi fun _ : p.Idx => ν
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have : IsProbabilityMeasure (Lines.drawn p.choices) := Lines.drawn_prob p.choices_nonempty
  obtain ⟨hch,hh⟩ := Reader.draw_change (Trials.change w r.fit) (Trials.stamped w)
  refine ⟨Trials.Draws p V,inferInstance,ρ.prod (Lines.drawn p.choices),inferInstance,
    Reader.draw (Trials.points w),Reader.draw (Trials.act w),hch,hh,?_⟩
  intro ι _ hι Θ _ hΘ
  have hj := fun F (hF : F ∈ p.choices) => Trials.joint w r.fit hι hΘ hF
  obtain ⟨ha,hd⟩ := Reader.draw_law (Θ := Θ) (ν := ρ)
    (B := ENNReal.ofReal (p.prices M)) p.choices_nonempty (Trials.change w r.fit)
    (fun F hF => (hj F hF).1) (fun F hF => (hj F hF).2)
  obtain ⟨G,hm,hp,hl,B,hb,hg⟩ := r.prepare w hη hu hι hΘ
  refine ⟨ha,hd.trans ?_,G,hm,hp,hl,fun X hx => (hg X hx).2.1,?_⟩
  · exact fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal hz) _
  · intro n hn
    exact Trials.success w r.fit win he hι hc hb hg (by omega : n ≤ 2)

end Ready

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
