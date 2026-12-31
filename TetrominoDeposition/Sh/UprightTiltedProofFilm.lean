/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Locality, change of
law and resampling on the space of films. Adapted from Shells.Tilted.Renewals and
Cell.FilmModel.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofPathTail
public import TetrominoDeposition.Sh.UprightTiltedProofBlocks
public import TetrominoDeposition.Sh.UprightTiltedProofMoment
public import TetrominoDeposition.Shells.Tilted.FilmVariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Cell (RecordZ)
open Cell.Chord
open Anchor (pre)

universe u

/-- Use the same fixed tilt on both sides of a change of probability
space. The physical score reader is divided by four. -/
lemma field_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {N : Ω → Counts} {N' : Ω' → Counts} (hn : Clocks P N) (hn' : Clocks Q N')
    (t : Time) (h : ℝ) (i : ℤ) : IdentDistrib (field N t h i) (field N' t h i) P Q := by
  have hid : IdentDistrib N N' P Q := Cell.independent_family hn.2.2.1 hn'.2.2.1
    (fun _ => hn.1.eval) (fun _ => hn'.1.eval) (fun j => Cell.site_law hn hn' j j)
  have hr := hid.comp (Cell.scores_meas.comp
    (measurable_id.prodMk (measurable_const (a := Upright.M))))
  let F := fun x : Cell.ScoreField => (x i (Cell.initialWindow t) .output (4*h)).1 / 4
  have hf : Measurable F := measurable_id.eval.eval.eval.eval.fst.div_const 4
  have hl := hr.comp hf
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm
    (hl.trans (IdentDistrib.of_ae_eq hl.aemeasurable_snd ?_))
  · filter_upwards [Cell.search_event hn] with ω hw
    exact (congrArg F (Cell.scores_eq hw.1 hw.2 Upright.M)).trans
      (barConversion.2 (N ω) hw.1 |>.2.2.2 hw.2 i (Cell.initialWindow t) .output h).symm
  · filter_upwards [Cell.search_event hn'] with ω hw
    exact (congrArg F (Cell.scores_eq hw.1 hw.2 Upright.M)).trans
      (barConversion.2 (N' ω) hw.1 |>.2.2.2 hw.2 i (Cell.initialWindow t) .output h).symm

/-- Representation of a maximum with an arbitrary starting point.
No launches on the unused half of the record enter the search. -/
lemma best_panel (paths : UprightPaths.{u}) {n : Counts} (hn : good n)
    {X : AxisZ} (hx : X.2 = (Anchor.axis n).2) (t : Time) (h : ℝ) (i : ℤ) :
    IsGreatest ((fun q : History => h*q.displacement + pay q) ''
        {q | Diameter.panel (-(t:ℝ)) (t:ℝ) X q ∧ q.start = i})
      (score (3/4) n full i (Cell.initialWindow t) .output h) := by
  have he (p : History) : Diameter.panel (-(t:ℝ)) (t:ℝ) X p ↔ path n (pre t) (pre 0) p := by
    rw [Diameter.panel,neg_add_cancel]
    have h₀ : pre 0 = before 0 := by simp [pre]
    rw [← h₀]
    exact ⟨negative_panel (t:=t) (p:=p) hx,negative_panel (t:=t) (p:=p) hx.symm⟩
  have hg := ((paths.agreement n hn).2 0 t bot_le i).2.2 h
  have hd (p : History) : h*p.displacement + pay p = tilted h p := by
    rw [History.displacement,Int.cast_sub,tilted,add_comm]
  constructor
  · obtain ⟨p,hp,hs,hg⟩ := hg.1
    exact ⟨p,⟨(he p).mpr hp,hs⟩,(hd p).trans hg⟩
  · rintro _ ⟨p,⟨hp,hs⟩,rfl⟩
    exact (hd p).trans_le (hg.2 ⟨p,(he p).mp hp,hs,rfl⟩)

/-- The resampling law retains the all-enabled flags almost surely. -/
def Ready (f : Film) : Prop := good (frames f) ∧ flags f = full

lemma ready {ρ : Measure Film} [IsProbabilityMeasure ρ] (hm : MarkedClocks 1 ρ frames flags) :
    ∀ᵐ f ∂ρ, Ready f := by
  filter_upwards [Cell.search_event hm.1, Slab.true_flags hm] with f h h' using ⟨h.1,h'⟩

lemma film_greatest (paths : UprightPaths.{u}) {f : Film} (hf : Ready f) (u : RecordZ) (v : ℝ → ℝ) (t : Time)
    (h : ℝ) :
    IsGreatest ((fun q : History => h*q.displacement-Upright.cost (v 0) q) '' {q | FromZero t (filmAxis u f) q})
      (barExcess frames flags v h t f) := by
  have heq : (filmAxis u f).2 = (Anchor.axis (frames f)).2 := by
    simp only [hf.2,Anchor.axis]
  have hg := best_panel paths hf.1 heq t h 0
  have he : ∀ q : History, FromZero t (filmAxis u f) q →
      h*q.displacement-Upright.cost (v 0) q = h*q.displacement+Upright.pay q-(t:ℝ)*v 0 := fun q hq => by
    rw [cost_panel hq.1]
    ring
  constructor
  · obtain ⟨q,hq,hs⟩ := hg.1
    exact ⟨q,hq,(he q hq).trans (congrArg (· - (t:ℝ)*v 0) hs)⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (he q hq).trans_le (sub_le_sub_right (hg.2 ⟨q,hq,rfl⟩) _)

lemma early_panel {f g : Film} {t : Time} (hf : Ready f) (hg : Ready g)
    (h : early t f = early t g) {p : History} {u : RecordZ}
    (hp : FromZero t (filmAxis u f) p) : FromZero t (filmAxis u g) p := by
  refine ⟨Diameter.splice_persist hp.1 ?_,hp.2⟩
  intro s hl hr e
  have h₁ : -(t:ℝ) ≤ s := HistoryJoin.time_mono hl
  have h₂ : s ≤ -(t:ℝ)+t := HistoryJoin.time_mono hr
  let r : Time := ⟨-s, by linarith⟩
  have hs : -(r:ℝ) = s := neg_neg s
  have hrt : r ≤ t := show -s ≤ (t:ℝ) by linarith
  have ha := early_launch (u:=u) (u':=u) hf.1.1 hg.1.1 h hrt (p.site (before s),e)
  rwa [hs] at ha

lemma early_score (paths : UprightPaths.{u}) {f g : Film} {v : ℝ → ℝ}
    (hf : Ready f) (hg : Ready g) {t : Time} (h : early t f = early t g) (κ : ℝ) :
    barExcess frames flags v κ t f = barExcess frames flags v κ t g := by
  have h₁ := film_greatest paths hf 0 v t κ
  have h₂ := film_greatest paths hg 0 v t κ
  have he : {q | FromZero t (filmAxis 0 f) q} = {q | FromZero t (filmAxis 0 g) q} :=
    Set.ext fun _ => ⟨early_panel hf hg h,early_panel hg hf h.symm⟩
  rw [he] at h₁
  exact h₁.unique h₂

end TetrominoDeposition.Sh.Upright.TiltedPanel
