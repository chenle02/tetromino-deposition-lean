/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Both prefix competitors stay optimal
after rerouting. Compare suffixes first. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofReroute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

variable {w : Witness.Datum} {left : Bool}

/-- The rerouted suffix cannot earn more than the old suffix. Thus the
prefix score cannot decrease, with the very same offer as before. -/
lemma optimal_prefix (U : UprightPaths.{u}) (hw : w.Quiet) (hr : w.r ≤ w.H)
    (hp : w.Through left s p) (hq : path w.m (pre w.H) (pre 0) q) (hst : q.start = p.start)
    (hpay : pay p ≤ pay q) (hz : q.site (pre w.r) = w.site left) :
    w.BestPrefix left (q.restrict (pre w.H) (pre w.r)) := by
  have hc : pre w.r ∈ Icc (pre w.H) (pre 0) :=
    ⟨(Gradient.pre_span hr).2.2.1, (Gradient.pre_span bot_le).2.2.1⟩
  obtain ⟨-, -, hps, -, -, hpa⟩ := Gradient.split_at U hw.1 hp.1.1 (.inl rfl) hc
  obtain ⟨hf, hl, hqs, hqe, -, hqa⟩ := Gradient.split_at U hw.1 hq (.inl rfl) hc
  have hrest := hp.2.2.2.2.2.2
    (show pay (q.restrict (pre w.r) (pre 0)) ∈ _ from ⟨_, hl, hz, rfl⟩)
  have hfront : pay (p.restrict (pre w.H) (pre w.r)) ≤
      pay (q.restrict (pre w.H) (pre w.r)) := by linarith
  have hfinish := hqe.trans hz
  obtain ⟨v, hscore, hbest⟩ := hp.2.2.1.2.2
  rw [Witness.ticket_eq, Witness.ticket_iff] at hscore
  obtain ⟨k, hk, rfl⟩ := hscore
  have hs : scored (w.offers left) (q.restrict (pre w.H) (pre w.r))
      ((Witness.menu w.list left).offer k + pay (q.restrict (pre w.H) (pre w.r))) := by
    rw [Witness.ticket_eq, Witness.ticket_iff]
    exact ⟨k, by rw [hqs, hst, ← hps, hk], rfl⟩
  refine ⟨hf, hfinish, _, hs, ⟨_, hf, hfinish, hs⟩, ?_⟩
  exact fun _ hv => (hbest.2 hv).trans (add_le_add le_rfl hfront)

lemma common_prefix (U : UprightPaths.{u}) (hw : w.Quiet)
    (h : Moves w.m w.H Y) (h1 : (w.H:ℝ)/2 ≤ w.o.1) (hs : s ≤ β)
    (hT : ∀ q, Trace.Near Y 0 w.H (ticket (Witness.menu w.list left)) β q →
      Trace.Reroute w.H Y q y)
    (hp : w.Through left s p) :
    ∃ a, w.BestPrefix left a ∧ a.On none (pre (middle w.H)) ∧
      a.site (pre (middle w.H)) = y := by
  obtain ⟨h0,h2⟩ := hw.2.1
  have hh := h0.trans h2
  have he : (w.r:ℝ) = (w.H:ℝ) - w.o.1 := Real.coe_toNNReal _ (by linarith)
  have hr : w.r ≤ middle w.H := NNReal.coe_le_coe.mp (by
    rw [he]
    change (w.H:ℝ) - w.o.1 ≤ 0.55 * w.H
    linarith)
  have ht := (mid_bounds hh).2
  have hcont := hp.1
  rw [Witness.ticket_eq] at hcont
  obtain ⟨q,hq,ha,hb,hy,hz⟩ := reroute h hh hT hcont hs h1 h2.le
  rw [← he] at hz
  have hopt := optimal_prefix U hw (hr.trans ht) hp hq ha hb (hz.trans hp.2.1)
  have hs₁ := (Gradient.pre_span ht).2.2.1
  have hs₂ := (Gradient.pre_span hr).2.2.1
  refine ⟨_, hopt, ⟨.inl rfl, hs₁, hs₂⟩, ?_⟩
  obtain ⟨hv,hf,hl⟩ := hq
  exact (((CuttingPlanarity.cutting _).1 q none hv _ _ (.inl rfl) (.inl rfl)
    ⟨hf.le, hs₁.trans hs₂, by rw [hl]; exact (Gradient.pre_span bot_le).2.2.1⟩).2 _
      ⟨hs₁,hs₂⟩).trans hy

lemma no_late (U : UprightPaths.{u}) (strict : Witness.Strict)
    (h : Moves m d.H Y) (hT : Trace.Together d.H W β Y)
    (hw : ∀ i, d.starts i → i ∈ siteWindow 0 W)
    (hs : 5*s+5 ≤ β) (h1 : (d.H:ℝ)/2 ≤ o.1) (hq : (d.atCut m o).Quiet)
    (he : (d.atCut m o).Positive → d.Evidence m o s D₀) : ¬ (d.atCut m o).Positive := by
  intro hp
  obtain ⟨y,-,ht⟩ := hT
  obtain ⟨p,q,ha,hb,-⟩ := (he hp).2.2.2.1
  have hc (l : Ordered.Offers) (hl : ∀ i, d.starts (l.site i)) :=
    (ht l.size l.nonempty l.site (fun i => hw _ (hl i)) l.offer).1
  obtain ⟨a,hpa,hoa,hea⟩ := common_prefix (left := true) (y := y) U hq h h1 hs
    (hc d.list (fun i => .inr ⟨i,rfl⟩)) ha
  obtain ⟨b,hpb,hob,heb⟩ := common_prefix (left := false) (y := y) U hq h h1 hs
    (hc (Exchange.single d.list) (fun _ => .inl rfl)) hb
  exact (strict _ hq hp).2 a b hpa hpb _ ⟨hoa,hob,hea.trans heb.symm⟩

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
