/- Le Chen. Association by inserting a ring. Adapted from Sh.Scales.TestAssociation,
itself from Ages.InsertRoute and Ages.KernelAssociation. -/
module

public import TetrominoDeposition.Sh.Rays.Tails.Reach
public import TetrominoDeposition.Ages.KernelAssociation
public import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Rays.Tail

open Graphical Cell

open Ages.Insert Ages.Diagram.Confined
open Ages.Diagram (confined_sum)
variable {n : Counts} {z : ℤ} {u : Time}

theorem length_lift (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool) (b : Bits)
    {s : Time} {x y q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : Route n (marks b) s x w cs y q) :
    ∀ w' : Set Time, w' ⊆ w → (∀ v ∈ w, ring n x v → v ∈ w') → w ⊆ Ioi s →
      (∀ v ∈ w, Ioo s v ⊆ w) →
      ∃ (cs' : List ℤ) (q' : ℤ), cs.length ≤ cs'.length ∧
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
      exact ⟨_, _, by simp, key⟩
    · refine ⟨[], 0, le_rfl, Route.stop fun v' hv' hc => ?_⟩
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
    obtain ⟨rest', q1, hq1, tail'⟩ := ih (Ioo s v) subset_rfl (fun v' hv' _ => hv')
      Ioo_subset_Ioi_self (fun v' hv' => Ioo_subset_Ioo_right hv'.2.le)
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
      refine ⟨_, _, ?_, Route.step huw (fires_new hn hu hq e b) (stay_hit e x)
        (fun v' hv' hc => ?_) (zero_reader e) tailR⟩
      · simp only [List.length_cons]
        omega
      · rcases (cover_add hn hu hq e b).mp hc with h | h
        · exact (last v' (hw' hv') (cover_iff.mpr h)).trans hvu.le
        · exact h.2.le
    · refine ⟨_, _, ?_, old_step w' hvw' fun v' hv' hc => ?_⟩
      · simp only [List.length_cons]
        omega
      · rcases (ring_add hn hu hq).mp hc with h | h
        · exact last v' (hw' hv') (cover_iff.mpr h)
        · obtain ⟨rfl, rfl⟩ := h
          exact not_lt.mp fun hlt => hz ⟨rfl, hv', hlt⟩

/-- The lift on a closed window (s,t]. -/
theorem length_window (hn : regular n) (hu : 0 < u) (hq : ∀ a, ¬ring n a u) (e : Bool)
    (b : Bits) {s t : Time} {x y q : ℤ} {cs : List ℤ}
    (h : Route n (marks b) s x (Ioc s t) cs y q) :
    ∃ (cs' : List ℤ) (q' : ℤ), cs.length ≤ cs'.length ∧
      Route (addRing z u n) (marks (addBit z (n z u) e b)) s x (Ioc s t) cs' y q' :=
  length_lift hn hu hq e b h _ subset_rfl (fun _ hv _ => hv) Ioc_subset_Ioi_self
    (fun _ hv => Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hv.2))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} (h : Clocks P N)

def scoreSet (u s : ℝ) (T : Time) : Set ClockField :=
  {F | ∃ (x q : ℤ) (cs : List ℤ), word F T cs 0 (Ioc 0 T) x q ∧
    s < (cs.length:ℝ) + u*x}

lemma scoreSet_meas (u s : ℝ) (T : Time) : MeasurableSet (scoreSet u s T) :=
  test_exists fun x => test_exists fun q => test_exists fun cs =>
    both (word_meas T cs x 0 q (fun _ => Ioc 0 T)
      fun i p => arrive_meas T i p measurableSet_Ioc) (test_const _)

include h

lemma scoreSet_up {u s : ℝ} (T : Time) :
    MonotoneByInsertion P 1 (fun ω => fieldOf (N ω) full) true
      (scoreSet u s T) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (0:ℝ) < t)
  have hu : (0 : Time) < t.toNNReal := Real.toNNReal_pos.mpr ht
  filter_upwards [regular_ae h,
    ae_all_iff.mpr fun i => quiet_at h i t.toNNReal] with ω hn hq
  simp only [↓reduceIte]
  rintro ⟨x, q, cs, hw, hs⟩
  have hr := (word_iff hn (tracks_field hn full T _) (confined_sum cs 0) Subset.rfl
    (moved_closed 0 0 T)).mp hw
  obtain ⟨cs', q', hqq, hr'⟩ := length_window (z := pt.1) hn hu hq pt.2 full hr
  have hw' := (word_iff (regular_add hn hu hq) (tracks_add hn hu hq pt.2 full T _)
    (confined_sum cs' 0) Subset.rfl (moved_closed 0 0 T)).mpr hr'
  exact ⟨x,q',cs',hw',hs.trans_le (add_le_add (Nat.cast_le.mpr hqq) le_rfl)⟩

lemma score_event (T : Time) (u s : ℝ) :
    ∀ᵐ ω ∂P, (s < anchorScore N T u 0 ω ↔
      fieldOf (N ω) full ∈ scoreSet u s T) := by
  filter_upwards [search_event h] with ω hω
  have hw (x q : ℤ) (cs : List ℤ) : word (fieldOf (N ω) full) T cs 0 (Ioc 0 T) x q ↔
      Route (N ω) (marks full) 0 0 (Ioc 0 T) cs x q := by
    simpa only [add_zero,zero_add] using
      (word_iff (x := x) (k := q) hω.1.1 (tracks_field hω.1.1 full T _)
        (confined_sum cs 0) Subset.rfl (moved_closed 0 0 T))
  have hg := score_greatest hω.1 T u 0
  constructor
  · intro hs
    obtain ⟨x,_,⟨cs,⟨q,hq⟩,rfl⟩,he⟩ := hg.1
    refine ⟨x,q,cs,(hw x q cs).mpr hq,?_⟩
    unfold anchorScore at hs
    rw [he,reward,Int.cast_zero,sub_zero] at hs
    linarith only [hs]
  · rintro ⟨x,q,cs,hw',hs⟩
    have hb := hg.2 ⟨x,_,⟨cs,⟨q,(hw x q cs).mp hw'⟩,rfl⟩,rfl⟩
    rw [reward,Int.cast_zero,sub_zero] at hb
    unfold anchorScore
    linarith only [hs,hb]

lemma kernel_assoc (T : Time) (u v s t : ℝ) :
    P.real {ω | s < anchorScore N T u 0 ω} * P.real {ω | t < anchorScore N T v 0 ω} ≤
      P.real {ω | s < anchorScore N T u 0 ω ∧ t < anchorScore N T v 0 ω} := by
  let A := scoreSet u s T
  let C := scoreSet v t T
  obtain ⟨-, hassoc⟩ := association 1 Ω P N (fun _ => full) (Mix.all_marked h)
  have key := hassoc Bool true (fun i => bif i then A else C)
    (fun i => by cases i <;> exact scoreSet_meas _ _ _)
    (fun i => by cases i <;> exact scoreSet_up h _)
  rw [Fintype.prod_bool] at key
  have hu := score_event h T u s
  have hv := score_event h T v t
  have e1 : P.real {ω | s < anchorScore N T u 0 ω} =
      P.real {ω | fieldOf (N ω) full ∈ A} :=
    measureReal_congr (eventuallyEqSet_iff.mpr hu)
  have e2 : P.real {ω | t < anchorScore N T v 0 ω} =
      P.real {ω | fieldOf (N ω) full ∈ C} :=
    measureReal_congr (eventuallyEqSet_iff.mpr hv)
  have e3 : P.real {ω | s < anchorScore N T u 0 ω ∧ t < anchorScore N T v 0 ω} =
      P.real {ω | ∀ i : Bool, fieldOf (N ω) full ∈ (bif i then A else C)} := by
    refine measureReal_congr (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hu, hv] with ω h1 h2
    simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
    exact (and_congr h1 h2).trans and_comm
  rw [e1, e2, e3]
  exact key

end TetrominoDeposition.Sh.Rays.Tail
