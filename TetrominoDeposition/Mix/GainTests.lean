/-
Le Chen. L:mix-a46, the gain: "all pairs are joined by paths in J with a reward that satisfies
P" is an increasing test of the launches of a later time interval. If J is a box, then the
test reads only the launches of the box. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LiftSeen
public import TetrominoDeposition.Mix.LossConfined
public import TetrominoDeposition.Cell.LocalCoverTarget

public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Graphical Cell
open Ages (Diagram)
open Ages.Diagram
open Ages.Diagram.Confined (Tracks word word_iff word_meas arrive_meas arrive active)
open Ages.Insert
open Ring.Lift (seen seen_cons)
open Ring.Confined (traceLine)

/-- All outputs of I₁ are joined to all inputs of I₂ on (s, s+T] by paths in J whose number of
launches satisfies P. -/
def linkTest (s T : Time) (I₁ I₂ J : Set ℤ) (P : ℤ → Prop) : Set ClockField :=
  {F | ∀ x ∈ I₁, ∀ y ∈ I₂, ∃ (q : ℤ) (cs : List ℤ), word (laterField s F) T cs x (Ioc 0 T) y q ∧
    seen x (Ring.Lift.visits x cs) ⊆ J ∧ P q}

/-- The words of a field, without the shift in time. -/
def wordLinks (T : Time) (I₁ I₂ J : Set ℤ) (P : ℤ → Prop) : Set ClockField :=
  {F | ∀ x ∈ I₁, ∀ y ∈ I₂, ∃ (q : ℤ) (cs : List ℤ), word F T cs x (Ioc 0 T) y q ∧
    seen x (Ring.Lift.visits x cs) ⊆ J ∧ P q}

lemma wordLinks_meas (T : Time) (I₁ I₂ J : Set ℤ) (P : ℤ → Prop) :
    MeasurableSet (wordLinks T I₁ I₂ J P) := by
  have h (x y q : ℤ) (cs : List ℤ) : MeasurableSet {F : ClockField |
      word F T cs x (Ioc 0 T) y q ∧ seen x (Ring.Lift.visits x cs) ⊆ J ∧ P q} :=
    (word_meas T cs y x q (fun _ => Ioc 0 T) fun i p => arrive_meas T i p measurableSet_Ioc).inter
      (test_const (seen x (Ring.Lift.visits x cs) ⊆ J ∧ P q))
  exact test_forall fun x => test_imp (test_const (x ∈ I₁)) <| test_forall fun y =>
    test_imp (test_const (y ∈ I₂)) <| test_exists fun q => test_exists fun cs => h x y q cs

lemma linkTest_meas (s T : Time) (I₁ I₂ J : Set ℤ) (P : ℤ → Prop) :
    MeasurableSet (linkTest s T I₁ I₂ J P) := laterField_meas s (wordLinks_meas T I₁ I₂ J P)

lemma arrive_congr {F F' : ClockField} {T : Time} {y : ℤ}
    (h : ∀ e, ∀ u ≤ T, F (y,e) u = F' (y,e) u) (p : Bool × ℕ) :
    arrive F T y p = arrive F' T y p := by
  unfold arrive arrival
  congr 1
  funext j
  simp only [h p.1 _ (min_le_right (CountingPath.d j) T)]

/-- A word reads the field only at the sites it visits. -/
lemma word_congr {F F' : ClockField} {T : Time} {J : Set ℤ}
    (h : ∀ i ∈ J, ∀ e, ∀ u ≤ T, F (i,e) u = F' (i,e) u) (cs : List ℤ) (y : ℤ) (w : Set Time)
    (x q : ℤ) (hs : seen y (Ring.Lift.visits y cs) ⊆ J) :
    word F T cs y w x q ↔ word F' T cs y w x q := by
  have hy : y ∈ J := hs (by simp [seen])
  have ha (p : Bool × ℕ) : arrive F T y p = arrive F' T y p := arrive_congr (h y hy) p
  have hact (w : Set Time) (p : Bool × ℕ) : active F T y w p ↔ active F' T y w p := by
    unfold active
    rw [ha, h y hy _ _ le_rfl]
  induction cs generalizing y w q with
  | nil => simp only [word, hact]
  | cons c cs ih =>
    have hs' : seen (y + c) (Ring.Lift.visits (y + c) cs) ⊆ J := by
      rw [Ring.Lift.visits, seen_cons] at hs
      exact (subset_insert _ _).trans hs
    have hy' : y + c ∈ J := hs' (by simp [seen])
    have hi (w : Set Time) (l : ℤ) := ih (y + c) w l hs' hy'
      (fun p => arrive_congr (h _ hy') p) (fun w p => by
        unfold active
        rw [arrive_congr (h _ hy') p, h _ hy' _ _ le_rfl])
    simp only [word, hact, ha, hi]

/-- With J a box, the test reads only the launches of the box in the time interval. -/
lemma linkTest_local (s T : Time) (I₁ I₂ : Set ℤ) (z R : ℝ) (P : ℤ → Prop) :
    SpatialTest.IsLocal (spaceTime s (s + T) z R) (linkTest s T I₁ I₂ (sitesNear z R) P) := by
  let G : (Observation → ℕ) → ClockField := fun r p u => if u ≤ T then r (p, s, s + u) else 0
  have hG : Measurable G := by
    refine Measurable.of_eval fun p => Measurable.of_eval fun u => ?_
    by_cases hu : u ≤ T
    · simpa only [G, ite_eq_left hu] using measurable_pi_apply (p, s, s + u)
    · simp only [G, ite_eq_right hu]
      exact measurable_const
  refine ⟨G ⁻¹' wordLinks T I₁ I₂ (sitesNear z R) P, hG (wordLinks_meas _ _ _ _ _), ?_⟩
  ext F
  have hr : ∀ i ∈ sitesNear z R, ∀ e, ∀ u ≤ T,
      laterField s F (i,e) u = G (region (spaceTime s (s + T) z R) F) (i,e) u := by
    intro i hi e u hu
    have hsub : Ioc s (s + u) ⊆ spaceTime s (s + T) z R (i,e) := fun v hv =>
      ⟨hi, hv.1, hv.2.trans (add_le_add_right hu s)⟩
    simp only [G, ite_eq_left hu, region, laterField]
    rw [ite_eq_left ⟨le_self_add, hsub⟩]
  simp only [linkTest, wordLinks, mem_preimage, mem_ofPred_eq]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => exists_congr fun q =>
    exists_congr fun cs => ?_
  constructor
  · rintro ⟨h, hJ, hP⟩
    exact ⟨(word_congr hr cs x _ y q hJ).1 h, hJ, hP⟩
  · rintro ⟨h, hJ, hP⟩
    exact ⟨(word_congr hr cs x _ y q hJ).2 h, hJ, hP⟩

lemma linkTest_read {n : Counts} {m : Bits} (hn : regular n) {s T : Time} {I₁ I₂ J : Set ℤ}
    {P : ℤ → Prop} : fieldOf n m ∈ linkTest s T I₁ I₂ J P ↔ ∀ x ∈ I₁, ∀ y ∈ I₂,
      ∃ (q : ℤ) (V : Set ℤ), traceLine n m s (Ioc s (s + T)) x y q V ∧ V ⊆ J ∧ P q := by
  simp only [linkTest, mem_ofPred_eq, later_word hn (fun T W => tracks_field hn m T W)]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => exists_congr fun q => ?_
  constructor
  · rintro ⟨cs, hr, hJ, hP⟩
    exact ⟨_, ⟨cs, hr, rfl⟩, hJ, hP⟩
  · rintro ⟨_, ⟨cs, hr, rfl⟩, hJ, hP⟩
    exact ⟨cs, hr, hJ, hP⟩

/-- If P is kept by a larger reward, then an added launch keeps the test. -/
lemma linkTest_up {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α Q N M) (s T : Time)
    (I₁ I₂ J : Set ℤ) {P : ℤ → Prop} (hP : ∀ q q', q ≤ q' → P q → P q') :
    MonotoneByInsertion Q α (fun ω => fieldOf (N ω) (M ω)) true (linkTest s T I₁ I₂ J P) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x hx y hy
  obtain ⟨q, cs, hw, hJ, hPq⟩ := h x hx y hy
  rw [later_word hn (fun T W => tracks_field hn (M ω) T W)] at hw
  obtain ⟨cs', q', hle, hV, hp⟩ := route_lift_seen (z := pt.1) hn hu hq pt.2 (M ω) hw _ subset_rfl
    (fun _ hv _ => hv) Ioc_subset_Ioi_self
    (fun _ hv => Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hv.2))
  exact ⟨q', cs', (later_word (regular_add (z := pt.1) hn hu hq)
    (fun T W => tracks_add hn hu hq pt.2 (M ω) T W) _ _ _ _ _ _).2 hp, hV ▸ hJ, hP q q' hle hPq⟩

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- Without launches at the two end times, a path over the half-open interval is a path over each
of the time sets, with the same reward and sites. -/
lemma piece_open {r f : ℝ} {w : Set Time} {x y q : ℤ} {V : Set ℤ}
    (hr : ∀ i, ¬ ring (X.N ω) i (X.physical r)) (hf : ∀ i, ¬ ring (X.N ω) i (X.physical f))
    (hw : Between X r f w)
    (h : traceLine (X.N ω) (X.B ω) (X.physical r)
      (Ioc (X.physical r) (X.physical f)) x y q V) : pieceOn X r w x y q V ω := by
  have h₁ : traceLine (X.N ω) (X.B ω) (X.physical r) (w ∩ Ioi (X.physical r)) x y q V := by
    refine (Ring.Confined.route_window fun u hu => ?_).1 h
    constructor
    · exact fun hi => ⟨hw.1 ⟨hi.1, hi.2.lt_of_ne fun he => hf x (he ▸ hu)⟩, hi.1⟩
    · exact fun hi => ⟨hi.2, (hw.2 hi.1).2⟩
  have no : ∀ u ∈ w ∩ {X.physical r}, ¬ ring (X.N ω) y u := by
    rintro u ⟨-, rfl⟩
    exact hr y
  exact ⟨y, q, 0, V, {y}, h₁, (Ring.Confined.route_empty no).2 ⟨rfl, rfl, rfl⟩,
    (add_zero _).symm, (union_eq_self_of_subset_right
      (singleton_subset_iff.2 (Ring.Box.trace_terminal h₁))).symm⟩

/-- The gain event is an increasing test. -/
lemma gain_reads {e t K : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (U J : Set ℤ) :
    ReadsAs X (gainIn X e (e + t) U J K) true
      (linkTest (X.physical e) (X.physical t) U U J fun q => pathCost X t q ≤ K) := by
  have hcost : ∀ q q' : ℤ, q ≤ q' → pathCost X t q' ≤ pathCost X t q := by
    intro q q' h
    have : X.d * q ≤ X.d * q' :=
      mul_le_mul_of_nonneg_left (Int.cast_le.2 h) (Real.sqrt_nonneg _)
    simp only [pathCost]
    linarith
  refine ⟨linkTest_meas _ _ _ _ _ _, ?_, linkTest_up X.clocks _ _ _ _ _ fun q q' h hK =>
    (hcost q q' h).trans hK⟩
  filter_upwards [regular_all X, quiet_all X (X.physical e), quiet_all X (X.physical (e + t))]
    with ω hn hq hq'
  rw [linkTest_read hn, ← X.physical_add he ht]
  constructor
  · intro h x hx y hy
    obtain ⟨q, V, hp, hV, hK⟩ := h (Ioc (X.physical e) (X.physical (e + t)))
      ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩ x hx y hy
    rw [add_sub_cancel_left] at hK
    exact ⟨q, V, (Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).1 hp, hV, hK⟩
  · intro h w hw x hx y hy
    obtain ⟨q, V, hp, hV, hK⟩ := h x hx y hy
    exact ⟨q, V, piece_open X hq hq' hw hp, hV, by rwa [add_sub_cancel_left]⟩

end OneDiagram

end TetrominoDeposition.Mix
