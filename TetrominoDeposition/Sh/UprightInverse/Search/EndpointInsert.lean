/-
Le Chen. T:sh-order, I9c. Inserting a clock preserves both endpoints and cannot decrease
the upright reward. Book, Chapter 20. Adapted from SQ1 Q11 Duration/EndpointInsert.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.EndpointBound
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Sh.UprightScales.TestAssociation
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

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Anchor
open Shells (History)
open Exchange.PriceIdentity (countsOf countsOf_meas countsOf_fieldOf insertAt_eq_fieldOf_gen)

variable {n m : Counts} {t u : Time} {i : ℤ}

/-- Ordinary histories and routes share the same word at every move reward. -/
private lemma endpoint_route_iff (hn : good n) {x y : ℤ} {cs : List ℤ} :
    (∃ k, Route n (Cell.marks full) 0 y (Ioc 0 t) cs x k) ↔
      ∃ p, path n (pre t) (pre 0) p ∧ p.start = y ∧ p.finish = x ∧ p.word = cs := by
  constructor
  · intro h
    have hcs : moves 1 n full 0 y (Ioc 0 t) cs x (reward 1 cs) := ⟨h,rfl⟩
    obtain ⟨p,hp,hy,hx,he,_⟩ := (moves_iff hn bot_le).mp hcs
    exact ⟨p,hp,hy,hx,he⟩
  · rintro ⟨p,hp,hy,hx,he⟩
    exact ((moves_iff hn (show (0 : Time) ≤ t from bot_le)).mpr
      ⟨p,hp,hy,hx,he,rfl⟩).1

/-- Lift the word on the entire closed window, also when the inserted ring
lies outside the window. A new stay pays one, while the old moves still pay 3/4. -/
lemma lift_endpoint_path (hn : good n) (hm : good m)
    (hq : ∀ j, ¬ring n j u)
    (hr : ∀ j r, ring m j r ↔ ring n j r ∨ (j = i ∧ r = u))
    {p : History} (hp : path n (pre t) (pre 0) p) :
    ∃ q, path m (pre t) (pre 0) q ∧ q.start = p.start ∧
      q.finish = p.finish ∧ reward (3/4) p.word ≤ reward (3/4) q.word := by
  have hu := ((hr i u).mpr (.inr ⟨rfl,rfl⟩)).1
  have ha := Exchange.PriceTable.InsertChain.good_addRing (z := i) hn hu hq
  obtain ⟨k,hk⟩ := (endpoint_route_iff (t := t) (x := p.finish) (y := p.start)
    (cs := p.word) hn).mpr ⟨p,hp,rfl,rfl,rfl⟩
  obtain ⟨ds,l,hle,hl⟩ :=
    UprightScales.Path.Diagram.reward_window (z := i) hn.1 hu hq true full hk
  have hb : Ages.Insert.addBit i (n i u) true full = full := by
    funext j
    simp [Ages.Insert.addBit,full]
  rw [hb] at hl
  obtain ⟨q,hq',hs,hf,he⟩ := (endpoint_route_iff ha).mp ⟨l,hl⟩
  refine ⟨q,transfer ha.1 hm.1 (span_pre bot_le) hq' ?_,hs,hf,he.symm ▸ hle⟩
  intro r _ _
  rw [hr,Ages.Insert.ring_add hn.1 hu hq]

lemma endpointBound_insert (hn : good n) (hm : good m)
    (hq : ∀ j, ¬ring n j u)
    (hr : ∀ j r, ring m j r ↔ ring n j r ∨ (j = i ∧ r = u))
    (t : Time) (J : Set ℤ) (R : ℤ → ℤ → ℝ) :
    endpointBound m t J R → endpointBound n t J R := by
  rw [endpointBound_moves hn, endpointBound_moves hm]
  rintro h y hy x cs _ ⟨hc,rfl⟩
  obtain ⟨p,hp,hy',hx',he⟩ := (endpoint_route_iff hn).mp hc
  obtain ⟨q,hq',hs,hf,hle⟩ := lift_endpoint_path hn hm hq hr hp
  rw [← he]
  exact hle.trans (h y hy x q.word _ ⟨(endpoint_route_iff hm).mpr
    ⟨q,hq',hs.trans hy',hf.trans hx',rfl⟩,rfl⟩)

/-- The proxy uses the total count, ignoring the division into the two
colour streams. Thus insertion of either colour adds an upright launch. -/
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

end TetrominoDeposition.Sh.Upright.Inverse.Search
