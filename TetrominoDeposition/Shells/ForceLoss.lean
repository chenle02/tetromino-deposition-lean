/-
Le Chen. The shortfall on an interval for histories at any time and site. Book, Chapter
16 (L:tt-shortfall).
-/
module

public import TetrominoDeposition.Shells.GainMove
public import TetrominoDeposition.Shells.HistoryJoin.Clocks
public import TetrominoDeposition.Shells.PassageAgreement.Closure
public import TetrominoDeposition.Cell.ShortfallTarget
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.ForceLoss

open Cell (AxisZ)
open Diameter (panel)
open Graphical GainMove HistoryJoin PassageAgreement

universe u

/-- A cheap path ending at time zero is a line path above the reward level. -/
lemma cheap_online {n : Counts} {b : Cell.Bits} {h : Cell.RecordZ} (hn : good n) {t : Time}
    {v l R : ℝ} {q : History} (hq : panel (-(t:ℝ)) t (axis n b h) q)
    (hs : |(q.start:ℝ)| ≤ R) (hc : q.cost v < l) :
    Ring.Lift.onLine t (Ring.exitStarts 0 R,0,0) (v*(t:ℝ)-l) n b := by
  obtain ⟨hv,h1,h2⟩ := hq
  have hz : (0:Time) ≤ t := zero_le
  have ha : q.Across (axis n b h) none (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := by
    refine ⟨hv,h1,h2.trans ?_⟩
    rw [neg_add_cancel]; simp
  have hm : (q.word,q.finish,q.reward) ∈ routes n (Cell.marks b) 0 t q.start := by
    rw [← (passageAgreement n hn b h 0 t hz q.start).1]
    exact ⟨q,ha,rfl,rfl⟩
  have hd : q.duration = t := by
    rw [History.duration,h1,h2]
    change -(t:ℝ)+t-(-(t:ℝ)) = t
    ring
  refine ⟨q.start,_,hm,⟨?_,q.start,List.mem_cons_self,by positivity⟩,?_⟩
  · simp only [Ring.exitStarts,Finset.mem_toList,Finset.mem_Icc]
    rw [Int.ceil_le,Int.le_floor]
    rw [abs_le] at hs
    constructor <;> linarith [hs.1,hs.2]
  · rw [History.cost,hd] at hc
    change v*(t:ℝ)-l < (q.reward:ℝ)
    linarith

/-- The velocity depends only on the law of the clocks. -/
lemma velocity_eq {α : unitInterval} {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {N : Ω → Counts} {M : Ω → Cell.Bits} {N' : Ω' → Counts} {M' : Ω' → Cell.Bits}
    (h : MarkedClocks α P N M) (h' : MarkedClocks α P' N' M') :
    Cell.velocity P N (Cell.marks ∘ M) = Cell.velocity P' N' (Cell.marks ∘ M') := by
  obtain ⟨ρ,hρ,hr,_⟩ := Cell.Chord.build_model h'
  exact (Cell.Chord.velocity_model h hr).trans (Cell.Chord.velocity_model h' hr).symm

/-- L:tt-shortfall for histories. The end is free and the range unrestricted. -/
theorem history_loss {α : unitInterval} (hα : 0 < (α:ℝ)) {B : ℝ → ℝ}
    (shift : AxisShift.{u}) (cond : Cell.ConditionalShortfall.{u})
    (hin : Cell.ShortfallInputs.{u} α B) :
    ∃ (δ t₁ : ℝ) (c : ℝ → ℝ), 0 < δ ∧ 0 < t₁ ∧ (∀ D, 1 ≤ D → 0 < c D) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let h := Cell.stored N M
        let f := Prod.map h h
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        ∀ D : ℝ, 1 ≤ D → ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
          c D ≤ (P.prod P).real {w | ∀ q, panel a t (f w) q →
            |(q.start:ℝ)-y| ≤ D*B t^2 → δ*B t ≤ q.cost v} := by
  obtain ⟨δ,t₁,c,hδ,ht₁,hc,hloss⟩ := cond α hα B hin
  refine ⟨δ,t₁,c,hδ,ht₁,hc,?_⟩
  intro Ω _ P _ N M hm h f v D hD t ht a y
  obtain ⟨C,_,hC,hl⟩ := shift
  obtain ⟨h1,h2⟩ := moved_clocks hm ((hl α Ω P N M hm (a+t) y).1)
    (fun X hX => (hC (a+t) y X hX).1)
  have hv := velocity_eq h1 hm
  let T : Time := ⟨t,ht₁.le.trans ht⟩
  have key := hloss (Ω×Ω) (P.prod P) _ _ h1 D hD T ht
  rw [hv] at key
  refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [h2,(hl α Ω P N M hm (a+t) y).2,Cell.search_event (Cell.cell_inputs h1).1]
    with w hw hL hg hon q hq hs
  by_contra hcon
  apply hon
  have hp : panel (-(T:ℝ)) t (C (a+t) y (f w)) (put (-(T:ℝ)-a) 1 (-y) q) := by
    refine put_panel (fun s _ z => ?_) hq
    have := hL (-(T:ℝ)+s) (z.1-y) z.2
    rw [show -(T:ℝ)+s+(a+t) = a+s by change -t+s+(a+t) = _; ring,sub_add_cancel] at this
    rw [show GainMove.tagAt 1 (-y) z = (z.1-y,z.2) by simp [GainMove.tagAt,siteAt,sub_eq_add_neg]]
    exact this.symm
  rw [hw.2] at hp
  refine cheap_online hg.1 hp ?_ ?_
  · change |((siteAt 1 (-y) q.start:ℤ):ℝ)| ≤ D*B t^2
    simpa [siteAt,sub_eq_add_neg] using hs
  · rw [put_cost (tagged hq.1)]
    exact not_le.mp hcon

end TetrominoDeposition.Shells.ForceLoss
