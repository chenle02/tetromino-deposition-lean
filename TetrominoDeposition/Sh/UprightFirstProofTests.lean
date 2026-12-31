/- Le Chen. T:sh-order, I14d, J1. The tests of the windows and of the arrays are measurable.
Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightFirstProofRead
public import TetrominoDeposition.Sh.UprightFirstProofBest
public import TetrominoDeposition.Exchange.Radii.Catch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical Shells Anchor
open Exchange (Clock Pairs System Cut)
open Exchange.Radii (Text Laid written Correct across_iff correct_test site_test post_laid
  stays_iff steps_layer decide' Offer offerAt offer_value)
open Shells.Variables (radius side)
open Swap (Scores)

/-- One copy, read from a measurable clock and a measurable cut. -/
structure Copy {E : Type*} [MeasurableSpace E] (d : Cuts.Data) (M : Swap.Space)
    (c : E → Clock) (o : E → Cut) : Prop where
  law : M.Law
  clock : Measurable c
  cut : Measurable o

namespace Copy

variable {E : Type*} [MeasurableSpace E] {d : Cuts.Data} {M : Swap.Space}
  {c : E → Clock} {o : E → Cut}

/-- The system of the copy at x. -/
abbrev sys (d : Cuts.Data) (c : E → Clock) (o : E → Cut) (x : E) : System :=
  Refill.system d (Swap.counts (c x)) (o x)

variable (h : Copy d M c o)
include h

lemma counts_meas : Measurable fun x => Swap.counts (c x) := h.law.2.1.1.comp h.clock

lemma good_meas : MeasurableSet {x | good (Swap.counts (c x))} :=
  (Swap.good_test h.law).preimage h.clock

lemma axis_meas : Measurable fun x => (sys d c o x).axis := by
  obtain ⟨C,hm,hc,-⟩ := Cell.axisTranslation.{0}
  have e (x : E) : (sys d c o x).axis =
      AxisShift.liftReader C ((o x).1-d.H) (o x).2 (axis (Swap.counts (c x))) := by
    have h0 := AxisShift.lift_store C ((o x).1-d.H) (o x).2
      (Cell.fieldOf 0 full, Cell.fieldOf (Swap.counts (c x)) full)
    refine Eq.trans ?_ h0.symm
    rw [hc _ _ _ (AxisShift.field_paths_of_regular zero_regular _)
      (AxisShift.field_paths_of_regular (Swap.regular_counts _) _), ← zero_field]
    rfl
  simp only [e]
  exact (AxisShift.lift_meas hm).comp ((h.cut.fst.sub_const _).prodMk
    (h.cut.snd.prodMk (Anchor.axis_meas.comp h.counts_meas)))

omit h [MeasurableSpace E] in
lemma axis_reg (x : E) : RegularAxis (sys d c o x).axis :=
  (system_axis (Swap.regular_counts _) _).1

lemma first_laid : Laid fun x => before (-(sys d c o x).cut.1) := Laid.before h.cut.fst.neg

lemma last_laid : Laid fun x => before (sys d c o x).rest :=
  Laid.before (measurable_const.sub h.cut.fst)

omit h [MeasurableSpace E] in
/-- The clause on the axis holds as soon as no launch is at the cut. -/
lemma admissible_iff (x : E) : Windows.Admissible (sys d c o x) ↔
    (0 < (o x).1 ∧ (o x).1 < d.H) ∧ good (Swap.counts (c x)) ∧
      (∀ k, d.list.site k < d.list.j) ∧
      ∀ i, ¬ ring (Swap.counts (c x)) i ((d.H : ℝ) - (o x).1).toNNReal := by
  refine ⟨fun h => ⟨h.time,h.good,h.ordered,h.quiet⟩, ?_⟩
  rintro ⟨h1,h2,h3,h4⟩
  refine ⟨h1,h2,rfl,h3,h4,fun s i e _ hs => ?_⟩
  have hs' : s < (d.H : ℝ) - (o x).1 := hs
  have hr : (0 : ℝ) ≤ (d.H : ℝ) - (o x).1 := by linarith [h1.2]
  have e1 : Launch (Bar.edgeAxis (Swap.counts (c x))) (s-(sys d c o x).rest) (i+(o x).2,e) ↔
      Launch (axis (Swap.counts (c x))) (s+((o x).1-d.H)) (i+(o x).2,e) := by
    have hq : s-(sys d c o x).rest = s+((o x).1-d.H) := by
      change s-((d.H : ℝ)-(o x).1) = _
      ring
    have hn : ¬ 0 < s+((o x).1-d.H) := by linarith
    rw [hq]
    simp only [Launch, ite_eq_right hn]
    rfl
  refine ((system_axis (Swap.regular_counts _) _).2 s i e).trans (Iff.trans ?_ e1.symm)
  refine and_iff_right_of_imp ?_
  rintro hl rfl
  have eq : (0 : ℝ)+((o x).1-d.H) = -((((d.H : ℝ)-(o x).1).toNNReal : Time) : ℝ) := by
    rw [Real.coe_toNNReal _ hr]
    ring
  rw [eq] at hl
  exact h4 _ ((launch_pre (Swap.regular_counts _) _ _ _).mp hl).1

lemma admissible_meas : MeasurableSet {x | Windows.Admissible (sys d c o x)} := by
  simp only [admissible_iff]
  refine ((measurableSet_lt measurable_const h.cut.fst).inter
    (measurableSet_lt h.cut.fst measurable_const)).inter
    (h.good_meas.inter ((test_const _).inter (test_forall fun i => ?_)))
  have hm : Measurable fun x => ((d.H : ℝ) - (o x).1).toNNReal :=
    continuous_real_toNNReal.measurable.comp (measurable_const.sub h.cut.fst)
  change MeasurableSet
    ({x | ring (Swap.counts (c x)) i ((d.H : ℝ) - (o x).1).toNNReal}ᶜ)
  apply MeasurableSet.compl
  simp only [fun x => Exchange.PriceTable.MeetingR.ring_read (Swap.regular_counts (c x)) i
    ((d.H : ℝ) - (o x).1).toNNReal]
  exact Exchange.PriceTable.MeetingR.ringRead_meas.preimage
    (((measurable_pi_apply i).comp h.counts_meas).prodMk hm)

lemma fits_meas (V : Windows.Pair) : MeasurableSet {x | Windows.Fits V (sys d c o x)} :=
  (test_const _).inter ((test_const _).inter ((h.first_laid.le (Laid.const _)).inter
    ((test_const _).inter ((test_const _).inter ((Laid.const _).le h.last_laid)))))

omit h [MeasurableSpace E] in
lemma pay_written (r : ZeroOption) (a b a' b' : Layer) (i : Text) (Y Z : Cell.AxisZ) :
    pay (written r a b i Y) = pay (written r a' b' i Z) := by
  simp only [pay, Bar.historyReward, written, List.map_map, Function.comp_def, decide',
    Bar.actionReward]

omit h [MeasurableSpace E] in
lemma offer_iff (s : System) (J : Bool) (y : ℤ) (v : ℝ) :
    Windows.offer s J y v ↔ Offer s.list J (y+s.cut.2) v := by
  cases J <;> simp [Windows.offer, Offer]

lemma offer_meas (J : Bool) (y : ℤ) (v : ℝ) :
    MeasurableSet {x | Offer d.list J (y+(o x).2) v} :=
  h.cut.snd (Set.to_countable {z : ℤ | Offer d.list J (y+z) v}).measurableSet

lemma catches_meas {V : Windows.Pair} {K : Set ℤ} (hK : V.region = {q | q.2 ∈ K})
    (ha : IsLayer none V.a) (hab : V.a ≤ V.b) (L : ℝ) {b : Bool → E → ℝ}
    (hb : ∀ J, Measurable (b J)) :
    ∃ Q : Set E, MeasurableSet Q ∧ ∀ x, (∀ J, Windows.best (sys d c o x) J = b J x) →
      (Windows.Catches V (sys d c o x) L ↔ x ∈ Q) := by
  let X := fun x => (sys d c o x).axis
  let p : ZeroOption → Text → E → History := fun r i x =>
    written r (before (-(sys d c o x).cut.1)) (before (sys d c o x).rest) i (X x)
  let Q : Set E := {x | ∀ (r : ZeroOption) (J : Bool) (i : Text)
      (k : Option (Fin d.list.size)), r ∈ Exchange.sixOptions → Correct r (p r i x) (X x) →
      Offer d.list J (i.1+(o x).2) (offerAt d.list k) →
      b J x - 5*L ≤ offerAt d.list k + pay (p r i x) →
        (p r i x).site V.a ∈ V.first ∧ (p r i x).site V.b ∈ V.second ∧
        (p r i x).site V.a ∈ K ∧ ∀ m ∈ i.2, V.a ≤ m.1.post (X x) → m.1.post (X x) ≤ V.b →
          (p r i x).site (m.1.post (X x)) ∈ K}
  refine ⟨Q, ?_, fun x hx => ?_⟩
  · refine test_forall fun r => test_forall fun J => test_forall fun i => test_forall fun k =>
      test_imp (test_const _) (test_imp (correct_test h.axis_meas h.first_laid h.last_laid r i)
        (test_imp (h.offer_meas J _ _) (test_imp ?_ ?_)))
    · have he (x : E) : pay (p r i x) = pay (written r default default i 0) := pay_written ..
      simp only [he]
      exact measurableSet_le ((hb J).sub_const _) measurable_const
    · have hm {q : E → Layer} (hq : Laid q) (N : Set ℤ) :
          MeasurableSet {x | (p r i x).site (q x) ∈ N} :=
        site_test h.axis_meas r i hq (Set.to_countable N).measurableSet
      exact (hm (Laid.const _) _).inter ((hm (Laid.const _) _).inter
        ((hm (Laid.const _) _).inter (test_forall fun m => test_imp (test_const (m ∈ i.2))
          (test_imp ((Laid.const _).le (post_laid h.axis_meas m.1))
            (test_imp ((post_laid h.axis_meas m.1).le (Laid.const _))
              (hm (post_laid h.axis_meas m.1) K))))))
  · have hs (r : ZeroOption) (i : Text) (hi : Correct r (p r i x) (X x)) :
        (∀ q, IsLayer r q → V.a ≤ q → q ≤ V.b → (time q, (p r i x).site q) ∈ V.region) ↔
          (p r i x).site V.a ∈ K ∧ ∀ m ∈ i.2, V.a ≤ m.1.post (X x) →
            m.1.post (X x) ≤ V.b → (p r i x).site (m.1.post (X x)) ∈ K := by
      have hl : IsLayer r V.a := by
        rcases ha with h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact absurd rfl h.1
      rw [hK]
      refine (stays_iff (K := K) hl hab (steps_layer hi)).trans (and_congr_right fun _ => ?_)
      exact List.forall_mem_map (l := i.2) (f := decide' r (X x))
        (P := fun d => V.a ≤ d.post → d.post ≤ V.b → (p r i x).site d.post ∈ K)
    have hO (J : Bool) (q : History) (v : ℝ) : (match J with
        | true => ∃ k : Fin (sys d c o x).list.size, (sys d c o x).list.site k =
            q.start + (sys d c o x).cut.2 ∧ v = (sys d c o x).list.offer k
        | false => q.start + (sys d c o x).cut.2 = (sys d c o x).list.j ∧ v = 0) ↔
          Offer d.list J (q.start + (o x).2) v := by cases J <;> rfl
    constructor
    · intro w r J i k h1 h2 h3 h4
      rw [← hx J] at h4
      obtain ⟨h5,h6,h7⟩ := w r h1 J (p r i x) _
        ⟨(across_iff (axis_reg x)).2 ⟨i,h2,rfl⟩, (hO J _ _).2 h3⟩ h4
      exact ⟨h5,h6,(hs r i h2).1 h7⟩
    · rintro w r h1 J q v ⟨h2,h3⟩ h4
      rw [hx J] at h4
      obtain ⟨i,h5,rfl⟩ := (across_iff (axis_reg x)).1 h2
      have h3' := (hO J _ _).1 h3
      obtain ⟨k,rfl⟩ := offer_value h3'
      obtain ⟨h6,h7,h8⟩ := w r J i k h1 h5 h3' h4
      exact ⟨h6,h7,(hs r i h5).2 h8⟩

lemma arrivals_scores (a : Layer) (J : Bool) (i : ℤ) :
    Scores fun x => Windows.arrivals (sys d c o x) a J i := by
  let p : Text → E → History := fun r x =>
    written none (before (-(sys d c o x).cut.1)) a r (sys d c o x).axis
  refine ⟨Option (Fin d.list.size) × Text, inferInstance, fun x r =>
    Correct none (p r.2 x) (sys d c o x).axis ∧
      Offer d.list J (r.2.1+(o x).2) (offerAt d.list r.1) ∧ (p r.2 x).finish = i,
    fun r => offerAt d.list r.1 + pay (written none default default r.2 0),
    fun r => ?_, fun x v => ?_⟩
  · exact (correct_test h.axis_meas h.first_laid (Laid.const _) none _).inter
      ((h.offer_meas J _ _).inter (measurableSet_eq_fun
        (site_test h.axis_meas none r.2 (Laid.const a)) measurable_const))
  · constructor
    · rintro ⟨q,w,h1,h2,h3,rfl⟩
      obtain ⟨r,h4,rfl⟩ := (across_iff (axis_reg x)).1 h1
      have h2' := (offer_iff _ _ _ _).1 h2
      obtain ⟨k,rfl⟩ := offer_value h2'
      exact ⟨(k,r),⟨h4,h2',h3⟩,congrArg (_ + ·) (pay_written ..)⟩
    · rintro ⟨⟨k,r⟩,⟨h1,h2,h3⟩,rfl⟩
      exact ⟨p r x,_,(across_iff (axis_reg x)).2 ⟨r,h1,rfl⟩,(offer_iff _ _ _ _).2 h2,h3,
        congrArg (_ + ·) (pay_written ..)⟩

lemma continuations_scores (b : Layer) (i : ℤ) :
    Scores fun x => Windows.continuations (sys d c o x) b i := by
  let p : Text → E → History := fun r x =>
    written none b (before (sys d c o x).rest) r (sys d c o x).axis
  refine ⟨Text, inferInstance, fun x r => Correct none (p r x) (sys d c o x).axis ∧ r.1 = i,
    fun r => pay (written none default default r 0), fun r => ?_, fun x v => ?_⟩
  · exact (correct_test h.axis_meas (Laid.const _) h.last_laid none _).inter (test_const _)
  · constructor
    · rintro ⟨q,h1,h3,rfl⟩
      obtain ⟨r,h4,rfl⟩ := (across_iff (axis_reg x)).1 h1
      exact ⟨r,⟨h4,h3⟩,pay_written ..⟩
    · rintro ⟨r,⟨h1,h3⟩,rfl⟩
      exact ⟨p r x,(across_iff (axis_reg x)).2 ⟨r,h1,rfl⟩,h3,pay_written ..⟩

end Copy

section Shifts

variable {E : Type*} [MeasurableSpace E] {S U : ℤ → E → Set ℝ}

/-- A countable set of scores has an attained maximum on a measurable event. -/
lemma attained_meas {S : E → Set ℝ} (h : Scores S) : MeasurableSet {x | ∃ m, IsGreatest (S x) m} := by
  have hu := h.upper
  obtain ⟨I,_,P,r,hm,he⟩ := h.read
  have eq : {x | ∃ m, IsGreatest (S x) m} = {x | ∃ i, P x i ∧ r i ∈ upperBounds (S x)} := by
    ext x
    constructor
    · rintro ⟨m,h1,h2⟩
      obtain ⟨i,hi,rfl⟩ := (he x m).mp h1
      exact ⟨i,hi,h2⟩
    · rintro ⟨i,hi,h2⟩
      exact ⟨r i,(he x _).mpr ⟨i,hi,rfl⟩,h2⟩
  rw [eq]
  exact test_exists fun i => (hm i).inter (hu (r i))

lemma shifted_meas (h : ∀ i, Scores (S i)) (g : ∀ i, Scores (U i)) (V : Set ℤ) :
    MeasurableSet {x | Shifted (fun i => S i x) (fun i => U i x) V} := by
  rcases V.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp [Shifted]
  let d := fun x => sSup (U j x) - sSup (S j x)
  have eq (x : E) (i : ℤ) (a : ℝ) :
      (∃ m, IsGreatest (S i x) m ∧ IsGreatest (U i x) (m+a)) ↔
      (∃ m, IsGreatest (S i x) m) ∧ (∃ m, IsGreatest (U i x) m) ∧
        sSup (U i x) - sSup (S i x) = a := by
    constructor
    · rintro ⟨m,h1,h2⟩
      exact ⟨⟨m,h1⟩,⟨_,h2⟩,by rw [h1.csSup_eq,h2.csSup_eq]; ring⟩
    · rintro ⟨⟨m,h1⟩,⟨q,h2⟩,h3⟩
      rw [h1.csSup_eq,h2.csSup_eq] at h3
      exact ⟨m,h1,by rwa [← h3,add_sub_cancel]⟩
  have fix (x : E) : Shifted (fun i => S i x) (fun i => U i x) V ↔
      ∀ i ∈ V, (∃ m, IsGreatest (S i x) m) ∧ (∃ m, IsGreatest (U i x) m) ∧
        sSup (U i x) - sSup (S i x) = d x := by
    simp only [Shifted,eq]
    constructor
    · rintro ⟨a,ha⟩
      exact (show d x = a from (ha j hj).2.2).symm ▸ ha
    · exact fun ha => ⟨_,ha⟩
  simp only [fix]
  exact test_forall fun i => test_imp (test_const _) ((attained_meas (h i)).inter
    ((attained_meas (g i)).inter (measurableSet_eq_fun ((g i).price.sub (h i).price)
      ((g j).price.sub (h j).price))))

end Shifts

namespace Copy

variable {E : Type*} [MeasurableSpace E] {d d' : Cuts.Data} {M : Swap.Space}
  {c c' : E → Clock} {o o' : E → Cut}

lemma arrays_meas (h : Copy d M c o) (h' : Copy d' M c' o') (V : Windows.Pair) :
    MeasurableSet {x | Arrays V (sys d c o x) (sys d' c' o' x)} :=
  (test_forall fun J => shifted_meas (h.arrivals_scores V.a J) (h'.arrivals_scores V.a J) _).inter
    (shifted_meas (h.continuations_scores V.b) (h'.continuations_scores V.b) _)

lemma works_meas (h : Copy d M c o) (t : Swap.Trial) (hg : t.B.Geometry) (j : ℕ) :
    MeasurableSet {x | Works t j (sys d c o x)} := by
  obtain ⟨b,hb,eb⟩ := best_model (s := sys d c o) (H := d.H) (l := d.list) h.counts_meas
    h.good_meas (fun _ => rfl) fun _ => rfl
  have hp : 0 < t.B.h * radius j := mul_pos hg.2.2.1.1 (by unfold radius; positivity)
  obtain ⟨Q,hQ,eQ⟩ := h.catches_meas (V := windows t.B j)
    (K := {i | |(i:ℝ)| < t.B.D / 2 * t.B.S.W (radius j)}) rfl (.inl rfl)
    (Prod.Lex.toLex_le_toLex.mpr (.inl (show -(t.B.h * radius j) < t.B.h * radius j by linarith)))
    t.L hb
  have eq : {x | Works t j (sys d c o x)} = {x | Windows.Admissible (sys d c o x)} ∩
      ({x | Windows.Fits (windows t.B j) (sys d c o x)} ∩ Q) := by
    ext x
    refine and_congr_right fun ha => and_congr_right fun _ => ?_
    exact eQ x (eb x ha.good)
  rw [eq]
  exact h.admissible_meas.inter ((h.fits_meas _).inter hQ)

end Copy

end TetrominoDeposition.Sh.Upright.Matching
