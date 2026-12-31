/-
Le Chen. T:sh-order. Inserting a clock preserves both endpoints and cannot decrease
square pay. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.EndpointBound
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Sh.Anchor.Insert
public import TetrominoDeposition.Exchange.PriceTable.InsertGood
public import TetrominoDeposition.Exchange.PriceIdentity.FieldDecode
public import TetrominoDeposition.Exchange.PriceIdentity.InsertGen
public import TetrominoDeposition.Cell.AssociationTarget
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Duration

open Graphical Anchor
open Shells (History)
open Shells.CuttingPlanarity (site_initial)
open Exchange.PriceIdentity (countsOf countsOf_meas countsOf_fieldOf insertAt_eq_fieldOf_gen)

variable {n m : Counts} {t u : Time} {i : ℤ}

/-- The same bound also covers an insertion outside (0,t], where the
original history transfers without changing a single decision. -/
lemma lift_endpoint_path (hn : good n) (hm : good m)
    (hq : ∀ j, ¬ring n j u)
    (hr : ∀ j r, ring m j r ↔ ring n j r ∨ (j = i ∧ r = u))
    {p : History} (hp : path n (pre t) (pre 0) p) :
    ∃ q, path m (pre t) (pre 0) q ∧ q.start = p.start ∧
      q.finish = p.finish ∧ pay p ≤ pay q := by
  have hs := span_pre (show (0 : Time) ≤ t from bot_le)
  by_cases h : pre t ≤ pre u ∧ post u ≤ pre 0
  · obtain ⟨q,hpath,hsites,hpay⟩ := insertStay n m hn hm i u hq hr _ _ hs h.1 h.2 p hp
    refine ⟨q,hpath,?_,?_,?_⟩
    · rw [← site_initial hpath.1,← site_initial hp.1,hpath.2.1,hp.2.1]
      exact hsites _ (on_path hp hs.1 ⟨le_rfl,hs.2.2.1⟩)
    · rw [History.finish,History.finish,hpath.2.2,hp.2.2]
      exact hsites _ (on_path hp hs.2.1 ⟨hs.2.2.1,le_rfl⟩)
    · rw [hpay]
      split <;> simp
  refine ⟨p,transfer hn.1 hm.1 hs hp ?_,rfl,rfl,le_rfl⟩
  intro r ha hb
  have hne : r ≠ u := fun e => h (e ▸ (show pre t ≤ pre r ∧ post r ≤ pre 0 from ⟨ha,hb⟩))
  simp only [hr,hne,and_false,or_false]

lemma endpointBound_insert (hn : good n) (hm : good m)
    (hq : ∀ j, ¬ring n j u)
    (hr : ∀ j r, ring m j r ↔ ring n j r ∨ (j = i ∧ r = u))
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    endpointBound m t J R → endpointBound n t J R := by
  rw [endpointBound_moves hn, endpointBound_moves hm]
  intro h y hy x cs z hcs
  obtain ⟨p,hp,hy',hx',_,hz⟩ := (moves_iff hn bot_le).mp hcs
  obtain ⟨q,hq',hs,hf,hle⟩ := lift_endpoint_path hn hm hq hr hp
  rw [← hz]
  exact hle.trans (h y hy x q.word (pay q) ((moves_iff hm bot_le).mpr
    ⟨q,hq',hs.trans hy',hf.trans hx',rfl,rfl⟩))

/-- The proxy uses the total count, ignoring the division into the two
colour streams. Thus insertion of either colour adds a square launch. -/
def endpointField (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) : Set Cell.ClockField :=
  countsOf ⁻¹' endpointEvent t J R

lemma endpointField_meas (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    MeasurableSet (endpointField t J R) :=
  countsOf_meas (endpointEvent_meas t J R)

lemma endpointField_iff (hn : good n) (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    Cell.fieldOf n full ∈ endpointField t J R ↔ endpointBound n t J R := by
  rw [endpointField, mem_preimage, countsOf_fieldOf hn.1]
  exact endpointEvent_iff hn t J R

lemma endpointField_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hc : Clocks P N)
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    Cell.MonotoneByInsertion P 1 (Cell.clocksOf N (fun _ => full)) false (endpointField t J R) := by
  rintro ⟨z,e⟩ _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [Cell.search_event hc, ae_all_iff.mpr fun j => Cell.quiet_at hc j r.toNNReal]
    with ω hn hq
  have hm := Exchange.PriceTable.InsertChain.good_addRing (z := z) hn.1 hu hq
  change Cell.insertAt (z,e) r.toNNReal (Cell.fieldOf (N ω) full) ∈ endpointField t J R →
    Cell.fieldOf (N ω) full ∈ endpointField t J R
  rw [endpointField_iff hn.1, insertAt_eq_fieldOf_gen hn.1.1, endpointField, mem_preimage,
    countsOf_fieldOf hm.1, endpointEvent_iff hm]
  exact endpointBound_insert hn.1 hm hq (i := z)
    (fun _ _ => Ages.Insert.ring_add hn.1.1 hu hq) t J R

end TetrominoDeposition.Sh.Duration
