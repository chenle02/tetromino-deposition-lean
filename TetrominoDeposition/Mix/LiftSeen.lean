/-
Le Chen. L:mix-a46, the loss: an added launch keeps the sites that a path visits, so "no cheap
path leaves the box" is a decreasing test. The lift is that of `Ages.Insert.route_lift`; here
the visited sites are recorded too. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LossTests
public import TetrominoDeposition.Ages.InsertRoute

public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Graphical Cell
open Ages (Diagram)
open Ages.Diagram
open Ages.Diagram.Confined (Tracks word word_iff word_meas arrive_meas)
open Ages.Insert
open Ring.Lift (seen visits seen_cons)

section Lift

variable {n : Counts} {z : ℤ} {u : Time}

lemma seen_stay (x : ℤ) (cs : List ℤ) : seen x (visits x (0 :: cs)) = seen x (visits x cs) := by
  rw [Ring.Lift.visits, seen_cons, add_zero]
  exact insert_eq_of_mem (by simp [seen])

/-- `Ages.Insert.route_lift`, with the visited sites. -/
theorem route_lift_seen (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {s : Time} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : Route n (marks b) s x w cs y q) :
    ∀ w' : Set Time, w' ⊆ w → (∀ v ∈ w, ring n x v → v ∈ w') → w ⊆ Ioi s →
      (∀ v ∈ w, Ioo s v ⊆ w) →
      ∃ cs' q', q ≤ q' ∧ seen x (visits x cs') = seen x (visits x cs) ∧
        Route (addRing z u n) (marks (addBit z (n z u) e b)) s x w' cs' y q' := by
  induction h with
  | @stop x w none =>
    intro w' hw' _ _ hdown
    by_cases hz : x = z ∧ u ∈ w'
    · obtain ⟨rfl, huw⟩ := hz
      have tailR : Route (addRing x u n) (marks (addBit x (n x u) e b)) s (x + 0) (Ioo s u)
          [] (x + 0) 0 := by
        refine Route.stop fun v' hv' hc => ?_
        rw [add_zero] at hc
        rcases (cover_add hn hu hq e b).mp hc with h | h
        · exact none v' (hdown u (hw' huw) hv') (cover_iff.mpr h)
        · exact (ne_of_lt hv'.2) h.2
      have key := Route.step huw (fires_new hn hu hq e b) (stay_hit e x)
        (fun v' hv' hc => by
          rcases (cover_add hn hu hq e b).mp hc with h | h
          · exact absurd (cover_iff.mpr h) (none v' (hw' hv'))
          · exact h.2.le) (zero_reader e) tailR
      rw [add_zero, add_zero] at key
      exact ⟨_, _, by rw [stay_weight]; norm_num, seen_stay x [], key⟩
    · refine ⟨[], 0, le_rfl, rfl, Route.stop fun v' hv' hc => ?_⟩
      rcases (cover_add hn hu hq e b).mp hc with h | h
      · exact none v' (hw' hv') (cover_iff.mpr h)
      · exact hz ⟨h.1, h.2 ▸ hv'⟩
  | @step x w v a g c rest y q0 hv fire hit last read tail ih =>
    intro w' hw' hring hs hdown
    obtain ⟨hr, rfl⟩ := fire
    have hxa : x = a := by
      simp only [marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hit
      exact hit
    subst hxa
    obtain ⟨rest', q1, hq1, hseen, tail'⟩ := ih (Ioo s v) subset_rfl (fun v' hv' _ => hv')
      Ioo_subset_Ioi_self (fun v' hv' => Ioo_subset_Ioo_right hv'.2.le)
    have hcons : seen x (visits x (c :: rest')) = seen x (visits x (c :: rest)) := by
      simp only [Ring.Lift.visits, seen_cons, hseen]
    have hvw' : v ∈ w' := hring v hv hr
    have hsv : s < v := hs hv
    have old_step : ∀ W : Set Time, v ∈ W →
        (∀ v' ∈ W, ring (addRing z u n) x v' → v' ≤ v) →
        Route (addRing z u n) (marks (addBit z (n z u) e b)) s x W (c :: rest') y
          (weight (marks b (x, leftLim (n x) v)) (x - x) c + q1) :=
      fun W hvW hlast => Route.step hvW (fires_old hn hu hq e b hr)
        (by simp [marks, (cell_data _).1])
        (fun v' hv' hc => hlast v' hv' (cover_iff.mp hc)) read tail'
    by_cases hz : x = z ∧ u ∈ w' ∧ v < u
    · obtain ⟨rfl, huw, hvu⟩ := hz
      have tailR : Route (addRing x u n) (marks (addBit x (n x u) e b)) s (x + 0) (Ioo s u)
          (c :: rest') y (weight (marks b (x, leftLim (n x) v)) (x - x) c + q1) := by
        rw [add_zero]
        refine old_step (Ioo s u) ⟨hsv, hvu⟩ fun v' hv' hc => ?_
        rcases (ring_add hn hu hq).mp hc with h | h
        · exact last v' (hdown u (hw' huw) hv') (cover_iff.mpr h)
        · exact absurd h.2 (ne_of_lt hv'.2)
      refine ⟨_, _, ?_, (seen_stay x _).trans hcons, Route.step huw (fires_new hn hu hq e b)
        (stay_hit e x)
        (fun v' hv' hc => ?_) (zero_reader e) tailR⟩
      · rw [stay_weight]
        omega
      · rcases (cover_add hn hu hq e b).mp hc with h | h
        · exact (last v' (hw' hv') (cover_iff.mpr h)).trans hvu.le
        · exact h.2.le
    · refine ⟨_, _, ?_, hcons, old_step w' hvw' fun v' hv' hc => ?_⟩
      · omega
      · rcases (ring_add hn hu hq).mp hc with h | h
        · exact last v' (hw' hv') (cover_iff.mpr h)
        · obtain ⟨rfl, rfl⟩ := h
          exact not_lt.mp fun hlt => hz ⟨rfl, hv', hlt⟩

end Lift

/-- Every path on (s, s+T] from the output y to the input x with q launches and the visited sites V
satisfies Q x y q V. -/
def allSeen (s T : Time) (Q : ℤ → ℤ → ℤ → Set ℤ → Prop) : Set ClockField :=
  {F | ∀ (x y q : ℤ) (cs : List ℤ), word (laterField s F) T cs y (Ioc 0 T) x q →
    Q x y q (seen y (visits y cs))}

lemma allSeen_meas (s T : Time) (Q : ℤ → ℤ → ℤ → Set ℤ → Prop) :
    MeasurableSet (allSeen s T Q) := by
  have h : MeasurableSet {F : ClockField | ∀ (x y q : ℤ) (cs : List ℤ),
      word F T cs y (Ioc 0 T) x q → Q x y q (seen y (visits y cs))} :=
    test_forall fun x => test_forall fun y => test_forall fun q => test_forall fun cs =>
      test_imp (word_meas T cs x y q (fun _ => Ioc 0 T) fun i p => arrive_meas T i p
        measurableSet_Ioc) (test_const (Q x y q (seen y (visits y cs))))
  exact laterField_meas s h

/-- The words of the later field are the routes of the samples, step by step. -/
lemma later_word {n : Counts} {m : Bits} {F : ClockField} (hn : regular n)
    (hf : ∀ T W, Tracks F n m 0 T 0 W) (s T : Time) (cs : List ℤ) (x y q : ℤ) :
    word (laterField s F) T cs y (Ioc 0 T) x q ↔
      Route n (marks m) s y (Ioc s (s + T)) cs x q := by
  simpa only [add_zero] using (word_iff (x := x) (k := q) hn (later_tracks hn hf s T _)
    (confined_sum cs y) Subset.rfl (moved_closed s 0 T))

lemma allSeen_read {n : Counts} {m : Bits} (hn : regular n) {s T : Time}
    {Q : ℤ → ℤ → ℤ → Set ℤ → Prop} :
    fieldOf n m ∈ allSeen s T Q ↔ ∀ (x y q : ℤ) (V : Set ℤ),
      Ring.Confined.traceLine n m s (Ioc s (s + T)) y x q V → Q x y q V := by
  simp only [allSeen, mem_ofPred_eq, later_word hn (fun T W => tracks_field hn m T W)]
  constructor
  · rintro h x y q V ⟨cs, hr, rfl⟩
    exact h x y q cs hr
  · exact fun h x y q cs hr => h x y q _ ⟨cs, hr, rfl⟩

/-- If Q is kept by a smaller reward, then the test is decreasing. -/
lemma allSeen_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α P N M) (s T : Time)
    {Q : ℤ → ℤ → ℤ → Set ℤ → Prop} (hQ : ∀ x y q q' V, q ≤ q' → Q x y q' V → Q x y q V) :
    MonotoneByInsertion P α (fun ω => fieldOf (N ω) (M ω)) false (allSeen s T Q) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x y q cs hw
  rw [later_word hn (fun T W => tracks_field hn (M ω) T W)] at hw
  obtain ⟨cs', q', hle, hV, hp⟩ := route_lift_seen (z := pt.1) hn hu hq pt.2 (M ω) hw _ subset_rfl
    (fun _ hv _ => hv) Ioc_subset_Ioi_self
    (fun _ hv => Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hv.2))
  have := h x y q' cs' ((later_word (regular_add (z := pt.1) hn hu hq)
    (fun T W => tracks_add hn hu hq pt.2 (M ω) T W) _ _ _ _ _ _).2 hp)
  rw [hV] at this
  exact hQ x y q q' _ hle this

end TetrominoDeposition.Mix
