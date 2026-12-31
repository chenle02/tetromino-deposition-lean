/-
Le Chen. Square IV.2. Read the old half from a deterministic origin and transport ordinary
paths in both directions. Book, Chapter 20. Only the nonpositive half of the old axis is
prescribed.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Clocks
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Exchange.OptionsRecentre

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange
open Shells.Interior (shiftAxis shiftPath shift_launch shift_across)
open Cell (AxisZ RecordZ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {X : AxisZ} {a b c : Layer} {p : History} {s : ℝ} {y : ℤ}

/-- One jointly measurable choice, independent of the clock realization. -/
def scan : ℝ → ℤ → AxisZ → AxisZ := Classical.choose axisShift.{0}

lemma scan_meas : Measurable (fun z : ℝ × ℤ × AxisZ => scan z.1 z.2.1 z.2.2) :=
  (Classical.choose_spec axisShift.{0}).1

lemma scan_regular (s : ℝ) (y : ℤ) (h : RegularAxis X) : RegularAxis (scan s y X) :=
  ((Classical.choose_spec axisShift.{0}).2.1 s y X h).1

lemma seen (h : RegularAxis X) (hq : ∀ z, ¬ Launch X s z) (y : ℤ) :
    SeenFrom s y (scan s y X) X := by
  intro t i e
  rw [scan,((Classical.choose_spec axisShift.{0}).2.1 s y X h).2]
  refine ⟨fun hl => ⟨?_,hl⟩,And.right⟩
  rintro rfl
  rw [zero_add] at hl
  exact hq _ hl

lemma scan_mp (h : Clocks P N) (s : ℝ) (y : ℤ) :
    MeasurePreserving (scan s y) (axisLaw P N) (axisLaw P N) := by
  obtain ⟨Λ,_,R,_,M,B,hm⟩ := Cell.bits_exist.{0} 1
  have k : Clocks R M := hm.1
  rw [axisLaw_eq h k]
  exact ((Classical.choose_spec axisShift.{0}).2.2 1 Λ R M _ (marked k) s y).1

/-- The actual sample occupies the negative half. -/
def extend (N : Ω → Counts) (w : Ω × Ω) : AxisZ := (record N w.2,record N w.1)

lemma extend_mp (h : Clocks P N) : MeasurePreserving (extend N) (P.prod P) (axisLaw P N) :=
  ((record_mp h).prod (record_mp h)).comp Measure.measurePreserving_swap

lemma extend_regular (h : Clocks P N) :
    ∀ᵐ w ∂P.prod P, RegularAxis (extend N w) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regular_ae h),
    Measure.quasiMeasurePreserving_snd.ae (regular_ae h)] with w ha hb
  exact ⟨_,_,_,_,hb,ha,rfl⟩

lemma extend_quiet (h : Clocks P N) (s : ℝ) :
    ∀ᵐ w ∂P.prod P, ∀ z, ¬Launch (extend N w) s z :=
  (Measure.measurePreserving_swap (μ := P) (ν := P)).quasiMeasurePreserving.ae
    ((AxisShift.quiet_pair (marked h) s).mono fun _ hw => hw.2)

lemma seen_ae (h : Clocks P N) (s : ℝ) (y : ℤ) :
    ∀ᵐ w ∂P.prod P, SeenFrom s y (scan s y (extend N w)) (extend N w) := by
  filter_upwards [extend_regular h,extend_quiet h s] with w hr hq
  exact seen hr hq y

/-- Agreement up to the final face. This includes an arbitrary good
filling having the specified rings. -/
def View (s : ℝ) (y : ℤ) (X : AxisZ) (n : Counts) : Prop :=
  ∀ (t : ℝ) (i : ℤ) (e : Bool), t+s ≤ 0 →
    (Launch X t (i,e) ↔ Launch (axis n) (t+s) (i+y,e))

omit [MeasurableSpace Ω] in
lemma extend_launch (N : Ω → Counts) (w : Ω × Ω) (t : ℝ) (ht : t ≤ 0) (k : Cell.Tag) :
    Launch (extend N w) t k ↔ Launch (axis (N w.1)) t k := by
  simp only [Launch,ite_eq_right ht.not_gt]
  rfl

omit [MeasurableSpace Ω] in
lemma view_of_seen {w : Ω × Ω} (h : SeenFrom s y X (extend N w)) : View s y X (N w.1) :=
  fun t i e ht => (h t i e).symm.trans (extend_launch N w _ ht _)

lemma move_time (s : ℝ) (a : Layer) : time (moveLayer s a) = time a + s := rfl

lemma View.outward (h : View s y X n) (hb : time b ≤ 0) (hp : path n a b p) :
    (carry (-s) (-y) p).Across X none (moveLayer (-s) a) (moveLayer (-s) b) := by
  refine movePath_across (X := shiftAxis (- -y) (axis n)) ((shift_across _).mpr hp) ?_
  intro t i e _ hl
  have ht : t ≤ time b := Prod.Lex.monotone_fst _ _ hl
  have hh := h (t + -s) i e (by simpa using ht.trans hb)
  simpa only [neg_add_cancel_right,neg_neg,shift_launch] using hh

lemma View.inward (h : View s y X n) (hb : time b ≤ 0)
    (hp : p.Across X none (moveLayer (-s) a) (moveLayer (-s) b)) :
    path n a b (carry s y p) := by
  suffices he : (carry s y p).Across (axis n) none
      (moveLayer s (moveLayer (-s) a)) (moveLayer s (moveLayer (-s) b)) by
    rwa [moveLayer_neg',moveLayer_neg'] at he
  refine movePath_across (X := shiftAxis (-y) X) ((shift_across _).mpr hp) ?_
  intro t i e _ hl
  have ht : t ≤ time b + -s := Prod.Lex.monotone_fst _ _ hl
  rw [shift_launch]
  simpa only [neg_add_cancel_right] using (h t (i + -y) e (by linarith)).symm

lemma carry_start (s : ℝ) (y : ℤ) (p : History) : (carry s y p).start = p.start + y :=
  sub_neg_eq_add _ _

lemma carry_finish (s : ℝ) (y : ℤ) (p : History) : (carry s y p).finish = p.finish + y :=
  carry_site p p.last

lemma carry_pay (s : ℝ) (y : ℤ) (p : History) : pay (carry s y p) = pay p := by
  simp only [pay,carry,movePath,shiftPath,List.length_map]

lemma carry_price (s : ℝ) (y : ℤ) (v : ℝ) (p : History) :
    Refill.cost v (carry s y p) = Refill.cost v p := by
  rw [Refill.cost,Refill.cost,carry_pay,carry_duration]

lemma carry_on_layer (s : ℝ) (y : ℤ) (hc : p.On none c) :
    (carry s y p).On none (moveLayer s c) :=
  ⟨moveLayer_isLayer hc.1,moveLayer_le.mpr hc.2.1,moveLayer_le.mpr hc.2.2⟩

lemma carry_off_layer {s : ℝ} {y : ℤ} (hc : (carry s y p).On none c) :
    p.On none (moveLayer (-s) c) := by
  refine ⟨moveLayer_isLayer hc.1,?_,?_⟩
  · rw [← moveLayer_le (s := s),moveLayer_neg']
    exact hc.2.1
  · rw [← moveLayer_le (s := s),moveLayer_neg']
    exact hc.2.2

end TetrominoDeposition.Sh.AnchorShell
