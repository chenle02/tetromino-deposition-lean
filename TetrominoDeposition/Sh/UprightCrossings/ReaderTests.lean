/-
Le Chen. T:sh-order, I13e–g. D3. Measurable crossing and segment tests on a pair of
regular clocks. Book, Chapter 20. Adapts Sh.AnchorCrossings.ReaderTests.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ReaderTube

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing.Reader

open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds)

open Graphical (test_const test_exists test_forall test_imp)

def newPts (X Y : Clock) : Points :=
  {u | Launch Y.1 u.1 u.2 ∧ ¬ Launch X.1 u.1 u.2}

lemma newPts_eq {X Y : Clock} {U : Points} (h : Adds U X Y) : newPts X Y = U := by
  ext ⟨t,z⟩
  exact ⟨fun ⟨hy,hx⟩ => ((h.2 t z).mp hy).resolve_left hx,
    fun hu => ⟨(h.2 t z).mpr (.inr hu),h.1 (t,z) hu z⟩⟩

private lemma launch_meas {M : Type} [MeasurableSpace M] {X : M → Clock}
    (hX : Measurable X) {t : M → ℝ} (ht : Measurable t) (z : Tag) :
    MeasurableSet {w | Launch (X w).1 (t w) z} := by
  have eq : {w | Launch (X w).1 (t w) z} =
      {w | ∃ j : Occurrence, j.active (X w).1 ∧ j.stamp (X w).1 = t w ∧ j.tag = z} := by
    ext w
    refine ⟨occurrence_of_launch (X w).2,?_⟩
    rintro ⟨j,hj,he,hz⟩
    change Launch (X w).1 (t w) z
    rw [← he,← hz]
    exact j.launch (X w).2 hj
  rw [eq]
  have hm := measurable_subtypeVal.comp hX
  exact test_exists fun j => (hm j.active_meas).inter
    ((measurableSet_eq_fun (j.stamp_meas.comp hm) ht).inter (test_const _))

def uses (U : Points) (p : History) := ∃ u ∈ U, p.Uses u.1 u.2

variable (q : Strip) {k : ℕ}

abbrev Sample (k : ℕ) := Clock × Clock × (Fin k → Datum)

private lemma axis_meas : Measurable (fun w : Sample k => w.2.1.1) :=
  measurable_subtypeVal.comp measurable_snd.fst

private lemma line_meas (n : Fin k) : Measurable (fun w : Sample k => w.2.2 n) :=
  (measurable_pi_apply n).comp measurable_snd.snd

private lemma uses_meas (a b : Mark) (i : Script) :
    MeasurableSet {w : Sample k | uses (newPts w.1 w.2.1) (path q a b i w.2.1.1)} := by
  have eq : {w : Sample k | uses (newPts w.1 w.2.1) (path q a b i w.2.1.1)} =
      {w : Sample k | ∃ e ∈ i.2, (e.1.stamp w.2.1.1,e.1.tag) ∈ newPts w.1 w.2.1} := by
    ext w
    constructor
    · rintro ⟨⟨t,z⟩,hu,d,hd,ht,hz⟩
      change d ∈ i.2.map (readDecision w.2.1.1) at hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      change e.1.stamp w.2.1.1 = t at ht
      have hez : e.1.tag = z := Option.some.inj hz
      exact ⟨e,he,by rw [ht,hez]; exact hu⟩
    · rintro ⟨e,he,hu⟩
      refine ⟨_,hu,readDecision w.2.1.1 e,?_,rfl,rfl⟩
      change _ ∈ i.2.map (readDecision w.2.1.1)
      exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [eq]
  refine test_exists fun e => ?_
  rw [ofPred_and]
  refine (test_const (e ∈ i.2)).inter ?_
  have hm := e.1.stamp_meas.comp (axis_meas (k := k))
  exact (launch_meas measurable_snd.fst hm e.1.tag).inter
    (launch_meas measurable_fst hm e.1.tag).compl

def crosses (l : Datum) (e σ : ℝ) (Y : Clock) : Prop :=
  ∃ p : History, p.Across Y.1 none (before q.a) (before (q.a+q.d*q.r)) ∧
    p.start = q.site l 0 ∧ p.finish = q.site l q.d ∧
    q.tube l e p ∧ cost q.v p ≤ (-σ+l.2.2+e)*q.S.B q.r

lemma crosses_meas (n : Fin k) (e σ : ℝ) :
    MeasurableSet {w : Sample k | crosses q (w.2.2 n) e σ w.2.1} := by
  let r (w : Sample k) (i : Script) := path q left right i w.2.1.1
  have eq : {w : Sample k | crosses q (w.2.2 n) e σ w.2.1} =
      {w : Sample k | ∃ i : Script, Checked (r w i) w.2.1.1 ∧
        (r w i).start = q.site (w.2.2 n) 0 ∧ (r w i).finish = q.site (w.2.2 n) q.d ∧
        testTube q (w.2.2 n) e (r w i) w.2.1.1 ∧
        cost q.v (r w i) ≤ (-σ+(w.2.2 n).2.2+e)*q.S.B q.r} := by
    ext w
    constructor
    · rintro ⟨p,hp,hs,hf,ht,hc⟩
      obtain ⟨i,hi,rfl⟩ := (readHistory_iff w.2.1.2).mp hp
      exact ⟨i,hi,hs,hf,(testTube_iff w.2.1.2 hp.1 (cut_time q left w.2.1.1)).mpr ht,hc⟩
    · rintro ⟨i,hi,hs,hf,ht,hc⟩
      have hv := (checked_iff w.2.1.2).mp hi
      exact ⟨r w i,⟨hv,rfl,rfl⟩,hs,hf,
        (testTube_iff w.2.1.2 hv (cut_time q left w.2.1.1)).mp ht,hc⟩
  rw [eq]
  have hl := line_meas n
  have hy := axis_meas (k := k)
  refine test_exists fun i => ?_
  rw [ofPred_and]
  refine (hy (path_checked q left right i)).inter ?_
  have hf := (path_site q left right i (cut_meas q right)).comp hy
  exact (measurableSet_eq_fun measurable_const (site_meas q 0 hl)).inter
    ((measurableSet_eq_fun hf (site_meas q q.d hl)).inter
      ((testTube_meas q left right i e hy hl).inter
        (measurableSet_le ((path_cost q left right i).comp hy)
          (((hl.snd.snd.const_add _).add_const _).mul_const _))))

def guard (l : Fin k → Datum) (e σ H : ℝ) (U : Points) (Y : Clock) : Prop :=
  ∀ a b, ∀ p : History, p.Across Y.1 none (cut q a Y.1) (cut q b Y.1) →
    q.inStrip p → uses U p → cost q.v p ≤ (-σ+H)*q.S.B q.r →
    time p.first ≤ q.a+e*q.r ∧ q.a+(q.d-e)*q.r ≤ time p.last ∧
    ∃ n, q.tube (l n) e p ∧ (-σ+(l n).2.2-e)*q.S.B q.r ≤ cost q.v p

lemma guard_meas (e σ H : ℝ) :
    MeasurableSet {w : Sample k | guard q w.2.2 e σ H (newPts w.1 w.2.1) w.2.1} := by
  let r (w : Sample k) (a b : Mark) (i : Script) := path q a b i w.2.1.1
  have eq : {w : Sample k | guard q w.2.2 e σ H (newPts w.1 w.2.1) w.2.1} =
      {w : Sample k | ∀ a b i, Checked (r w a b i) w.2.1.1 →
        q.inStrip (r w a b i) → uses (newPts w.1 w.2.1) (r w a b i) →
        cost q.v (r w a b i) ≤ (-σ+H)*q.S.B q.r →
        time (r w a b i).first ≤ q.a+e*q.r ∧ q.a+(q.d-e)*q.r ≤ time (r w a b i).last ∧
        ∃ n, testTube q (w.2.2 n) e (r w a b i) w.2.1.1 ∧
          (-σ+(w.2.2 n).2.2-e)*q.S.B q.r ≤ cost q.v (r w a b i)} := by
    ext w
    constructor
    · intro h a b i hi ht hu hc
      have hv := (checked_iff w.2.1.2).mp hi
      obtain ⟨h₁,h₂,n,hn,hc'⟩ := h a b (r w a b i) ⟨hv,rfl,rfl⟩ ht hu hc
      exact ⟨h₁,h₂,n,(testTube_iff w.2.1.2 hv (cut_time q a w.2.1.1)).mpr hn,hc'⟩
    · intro h a b p hp ht hu hc
      obtain ⟨i,hi,rfl⟩ := (readHistory_iff w.2.1.2).mp hp
      obtain ⟨h₁,h₂,n,hn,hc'⟩ := h a b i hi ht hu hc
      exact ⟨h₁,h₂,n,(testTube_iff w.2.1.2 hp.1 (cut_time q a w.2.1.1)).mp hn,hc'⟩
  rw [eq]
  have hy := axis_meas (k := k)
  refine test_forall fun a => test_forall fun b => test_forall fun i =>
    test_imp (hy (path_checked q a b i)) ?_
  have ha := cut_meas q a
  have hb := cut_meas q b
  have hc := (path_cost q a b i).comp hy
  refine test_imp (hy (((layer_const (before q.a)).le ha).inter
      (hb.le (layer_const (after (q.a+q.d*q.r)))))) <|
    test_imp (uses_meas q a b i) <|
    test_imp (measurableSet_le hc measurable_const) ?_
  refine (measurableSet_le (ha.1.comp hy) measurable_const).inter
    ((measurableSet_le measurable_const (hb.1.comp hy)).inter (test_exists fun n => ?_))
  have hl := line_meas n
  exact (testTube_meas q a b i e hy hl).inter
    (measurableSet_le (((hl.snd.snd.const_add _).sub_const _).mul_const _) hc)

end TetrominoDeposition.Sh.Upright.Crossing.Reader
