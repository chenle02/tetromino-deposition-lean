/-
Le Chen. T:sh-order. Unchanged prefix and genuine redrawn counts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Persistence
public import TetrominoDeposition.Cell.SlabRedrawReal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField Tag SitePaths fieldOf clocksOf counts_mono left_near field_sites)
open Cell.Competition (countsOf countsOf_field)
open Cell.Redraw (prefixAt)
open Cell.BoxRedraw (redraw)

/-- Equality of the two restarted streams preserves all strictly subsequent launches.
No equality at the cut itself is needed. -/
lemma samePrefix_of_restart {x y : ClockField} (hx : SitePaths x) (hy : SitePaths y)
    {s : Time} (he : prefixAt s x = prefixAt s y) (t : Time) :
    SamePrefix (countsOf x) (countsOf y) s t := by
  have agree (p : Tag) (v : Time) (hv : s ≤ v) :
      x p v - x p s = y p v - y p s := by
    have h := congrFun (congrFun he p) (v - s)
    change x p (s + (v - s)) - x p s = y p (s + (v - s)) - y p s at h
    rwa [add_tsub_cancel_of_le hv] at h
  intro u hu i
  have eqv (v : Time) (hv : s ≤ v) :
      countsOf x i v + countsOf y i s = countsOf y i v + countsOf x i s := by
    have a := agree (i,true) v hv
    have b := agree (i,false) v hv
    have c := (hx (i,true)).2.1 hv
    have d := (hx (i,false)).2.1 hv
    have e := (hy (i,true)).2.1 hv
    have f := (hy (i,false)).2.1 hv
    unfold countsOf
    omega
  have hu0 : 0 < u := lt_of_le_of_lt bot_le hu.1
  obtain ⟨q,hq,xq⟩ := left_near (counts_mono hx i) hu0
  obtain ⟨r,hr,yr⟩ := left_near (counts_mono hy i) hu0
  let v := max s (max q r)
  have hv : v < u := max_lt hu.1 (max_lt hq hr)
  have h1 := eqv u hu.1.le
  have h2 := eqv v (le_max_left _ _)
  unfold ring
  rw [← xq v ((le_max_left _ _).trans (le_max_right _ _)) hv,
      ← yr v ((le_max_right _ _).trans (le_max_right _ _)) hv]
  simp only [hu0, true_and]
  omega

/-- Redrawing a deterministic box below the cut produces good counts and
preserves the prefix on a single event of full product measure. -/
lemma redraw_good_prefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → Counts} (hc : MarkedClocks 1 μ N (fun _ => full))
    (S : Set ℤ) {u v s : Time} (huv : u ≤ v) (hvs : v ≤ s) (t : Time) :
    ∀ᵐ w ∂μ.prod μ,
      let x := clocksOf N (fun _ => full) w.1
      let y := redraw S u v x (clocksOf N (fun _ => full) w.2)
      good (N w.1) ∧ good (countsOf y) ∧ prefixAt s x = prefixAt s y ∧
        SamePrefix (N w.1) (countsOf y) s t := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc.1).2,
    Cell.Slab.redraw_real hc S huv s] with w hn hw
  obtain ⟨n',b',hn',_,hy⟩ := hw
  let x := clocksOf N (fun _ => full) w.1
  let y := redraw S u v x (clocksOf N (fun _ => full) w.2)
  have hx : SitePaths x := field_sites hn.1 full
  have hy' : SitePaths y := by
    change y = fieldOf n' b' at hy
    rw [hy]
    exact field_sites hn'.1 b'
  have hp : prefixAt s x = prefixAt s y :=
    (Cell.Slab.redraw_prefix (S := S) huv hvs hx (clocksOf N (fun _ => full) w.2)).symm
  have hpre := samePrefix_of_restart hx hy' hp t
  have ex : countsOf x = N w.1 := countsOf_field hn.1 full
  rw [ex] at hpre
  refine ⟨hn, ?_, hp, hpre⟩
  change y = fieldOf n' b' at hy
  change good (countsOf y)
  rw [hy, countsOf_field hn'.1]
  exact hn'

end TetrominoDeposition.Sh.Contacts
