/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Redraw, Persistence,
WeightedPrefix.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Prefix
public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Cell.SlabRedrawReal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n m : Counts} {r s t : Time} {d : ℝ}

/-- Agreement on the untouched physical interval. A launch at r may change. -/
def SamePrefix (n m : Counts) (r t : Time) : Prop :=
  ∀ u ∈ Ioc r t, ∀ i, ring n i u ↔ ring m i u

lemma SamePrefix.symm (e : SamePrefix n m r t) : SamePrefix m n r t :=
  fun u hu i => (e u hu i).symm

lemma SamePrefix.sub (e : SamePrefix n m r t) {v : Time} (hrs : r ≤ s) (hvt : v ≤ t) :
    SamePrefix n m s v :=
  fun u hu => e u ⟨hrs.trans_lt hu.1, hu.2.trans hvt⟩

/-- The same launches give the same words. The use of constant marks
is essential because the indices on the two streams need not agree. -/
lemma SamePrefix.route (e : SamePrefix n m r t) {i j q : ℤ} {cs : List ℤ}
    {w : Set Time} (hw : w ⊆ Ioc r t)
    (h : Route n (Cell.marks full) r i w cs j q) :
    Route m (Cell.marks full) r i w cs j q := by
  have hf (u : Time) (hu : u ∈ Ioc r t) (x : ℤ) (g : Mark) :
      fires n (Cell.marks full) x u g ↔ fires m (Cell.marks full) x u g :=
    and_congr (e u hu x) Iff.rfl
  have hc (u : Time) (hu : u ∈ Ioc r t) (x : ℤ) :
      cover n (Cell.marks full) x u ↔ cover m (Cell.marks full) x u :=
    exists_congr fun a => exists_congr fun g => and_congr (hf u hu a g) Iff.rfl
  induction h with
  | stop none => exact .stop fun u hu hv => none u hu ((hc u (hw hu) _).mpr hv)
  | step hu fire hit last read _ ih =>
    exact .step hu ((hf _ (hw hu) _ _).mp fire) hit
      (fun v hv hv' => last v hv ((hc v (hw hv) _).mpr hv')) read
      (ih fun _ hv => ⟨hv.1, hv.2.le.trans (hw hu).2⟩)

lemma SamePrefix.best_eq (e : SamePrefix n m r t) (i j : ℤ) :
    best (3/4) n full r t i j = best (3/4) m full r t i j := by
  have he : valuesAt (3/4) n full r t i j = valuesAt (3/4) m full r t i j := by
    ext v
    exact exists_congr fun _ => and_congr (exists_congr fun _ =>
      ⟨e.route Subset.rfl, e.symm.route Subset.rfl⟩) Iff.rfl
  unfold best
  rw [he]

lemma SamePrefix.arrival_eq (e : SamePrefix n m r t) (A : Sources) (i : ℤ) :
    arrivalScore n t r A i = arrivalScore m t r A i := by
  simp only [arrivalScore, e.best_eq]

lemma SamePrefix.priced_eq (e : SamePrefix n m r t) (A B : Sources) (a : ℤ) :
    priced n t r A B a = priced m t r A B a := by
  funext i
  simp only [priced, e.arrival_eq]

/-- Every bound on the free-score difference at r propagates to all
sites at every larger physical cut s. No maximizer is selected measurably. -/
lemma SamePrefix.continuation_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, continuation n r i ≤ continuation m r i + d)
    (hrs : r ≤ s) (hst : s ≤ t) (i : ℤ) :
    continuation n s i ≤ continuation m s i + d := by
  obtain ⟨j, hj⟩ := (continuation_cut hp hs hn hrs i).1
  dsimp only at hj
  have up := (continuation_cut hp hs hm hrs i).2 (mem_range_self j)
  apply WithBot.coe_le_coe.mp
  rw [← hj, (e.sub le_rfl hst).best_eq, WithBot.coe_add]
  refine le_trans ?_ (add_le_add_left up _)
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (hd j)) _

lemma SamePrefix.continuation_abs (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hrs : r ≤ s) (hst : s ≤ t) (i : ℤ) :
    |continuation m s i - continuation n s i| ≤ d := by
  have f := e.continuation_le hp hs hn hm
    (d := d) (fun j => by linarith only [(abs_le.mp (hd j)).1]) hrs hst i
  have g := e.symm.continuation_le hp hs hm hn
    (d := d) (fun j => by linarith only [(abs_le.mp (hd j)).2]) hrs hst i
  exact abs_le.mpr ⟨by linarith only [f], by linarith only [g]⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n m : Counts} {r s t : Time} {d h H : ℝ} {A B : Sources} {a : ℤ}

lemma SamePrefix.total_le (e : SamePrefix n m s t)
    (hd : ∀ i, continuation n s i ≤ continuation m s i + d) (A B : Sources) (a i : ℤ) :
    total n t s A B a i ≤ total m t s A B a i + (d : WithBot ℝ) := by
  unfold total
  rw [e.priced_eq]
  dsimp only
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (hd i)) _

lemma Contact.mono (e : Contact n t s A B a h) (hH : h ≤ H) :
    Contact n t s A B a H := by
  obtain ⟨i, hi, hu⟩ := e
  exact ⟨i, hi, fun k => ⟨(hu k).1.trans (add_le_add_right (WithBot.coe_le_coe.mpr hH) _),
    (hu k).2.trans (add_le_add_right (WithBot.coe_le_coe.mpr hH) _)⟩⟩

/-- A comparison at the observation propagates to every earlier age
and every price. The same pair works, including a tie on the left. -/
lemma SamePrefix.contact (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (hrs : r ≤ s) (hst : s ≤ t)
    (he : Contact n t s A B a h) : Contact m t s A B a H := by
  have hφ := e.continuation_abs hp hs hn hm hd hrs hst
  have pre := e.sub hrs le_rfl
  have up := pre.total_le (d := d)
    (fun j => by linarith only [(abs_le.mp (hφ j)).1]) A B a
  have down := pre.symm.total_le (d := d)
    (fun j => by linarith only [(abs_le.mp (hφ j)).2]) A B a
  have comp (i k : ℤ) (hu : total n t s A B a k ≤ total n t s A B a i + (h : WithBot ℝ)) :
      total m t s A B a k ≤ total m t s A B a i + (H : WithBot ℝ) := by
    refine (down k).trans ((add_le_add_left (hu.trans (add_le_add_left (up i) _)) _).trans ?_)
    simp only [add_assoc, ← WithBot.coe_add]
    exact add_le_add_right (WithBot.coe_le_coe.mpr (by linarith only [hH])) _
  obtain ⟨i, hi, hu⟩ := he
  change opposite (priced n t s A B a i) (priced n t s A B a (i + 1)) at hi
  rw [pre.priced_eq] at hi
  exact ⟨i, hi, fun k => ⟨comp i k (hu k).1, comp _ k (hu k).2⟩⟩

lemma earlier_mono (n : Counts) (t r : Time) (A B : Sources) (hH : h ≤ H) :
    earlier n t r A B h ≤ earlier n t r A B H :=
  tsum_le_tsum fun _ => lintegral_mono (indicator_le_indicator_of_subset
    (fun _ he => Contact.mono he hH) bot_le)

lemma contactTime_mono (n : Counts) (t : Time) (A B : Sources) (hH : h ≤ H) :
    contactTime n t A B h ≤ contactTime n t A B H :=
  earlier_mono n t 0 A B hH

lemma SamePrefix.earlier_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (A B : Sources) :
    earlier n t r A B h ≤ earlier m t r A B H := by
  refine tsum_le_tsum fun a => setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
  have hrz : r ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal z ((NNReal.coe_nonneg r).trans hz.1.le)]
    exact hz.1.le
  have hzt := Real.toNNReal_le_iff_le_coe.mpr hz.2
  by_cases he : Contact n t z.toNNReal A B a h
  · rw [indicator_of_mem he, indicator_of_mem (e.contact hp hs hn hm hd hH hrz hzt he)]
  · rw [indicator_of_notMem he]
    exact bot_le

/-- The old indicator times the old earlier power is bounded by the new
integrand, including the order-one case where the exponent is zero. -/
lemma SamePrefix.weight_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hH : h + 2 * d ≤ H) (hrt : r ≤ t) (A B : Sources) (a : ℤ) (k : ℕ) :
    {s | Contact n t s A B a h}.indicator (fun s => earlier n t s A B h ^ k) r ≤
      {s | Contact m t s A B a H}.indicator (fun s => earlier m t s A B H ^ k) r := by
  by_cases he : Contact n t r A B a h
  · rw [indicator_of_mem he, indicator_of_mem (e.contact hp hs hn hm hd hH le_rfl hrt he)]
    exact pow_le_pow_left₀ bot_le (e.earlier_le hp hs hn hm hd hH A B) k
  · rw [indicator_of_notMem he]
    exact bot_le

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
