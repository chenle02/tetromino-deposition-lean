/-
The finite evaluation stops at a prescribed depth. Its inputs are the
initial profile and the record stopped at T. Stabilization defines the
value even when no global bound on search depth is given to the reader.
-/
module

public import TetrominoDeposition.Graphical.Answer
public import TetrominoDeposition.Graphical.Stop

@[expose] public section
noncomputable section

open MeasureTheory Function Filter Set
open scoped Topology

namespace TetrominoDeposition.Graphical

variable {A : Type} {F : Rule A} {n : Counts} {b : Marks} {h : Profile A}
  {s T : Time} {x : ℤ} {w : Set Time} {y : A}

def trunc (F : Rule A) (n : Counts) (b : Marks) (s T : Time) (h : Profile A) :
    ℕ → ℤ → Set Time → A
  | 0, x, _ => h x
  | k+1, x, w =>
    pick (latest n b T x w) (fun p =>
      applyMark F (b p) (x-p.1)
        (fun c => trunc F n b s T h k (p.1+c) (Ioo s (stamp n T p))) (h x)) (h x)

def readAt (F : Rule A) (s T : Time) (x : ℤ) (z : (Counts × Marks) × Profile A) :=
  stable (fun k => trunc F z.1.1 z.1.2 s T z.2 k x (Ioc s T)) (z.2 x)

def flow (F : Rule A) : Flow A :=
  fun n b s h T x => readAt F s T x (stopped n b T, h)

section Measurable

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}
  {H : Ω → Profile A}

lemma trunc_measurable (hF : Reads F) (hn : Measurable N) (hb : Measurable B)
    (hh : Measurable H) (s T : Time) (k : ℕ) (x : ℤ) (W : Ω → Set Time)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ W ω}) :
    Measurable fun ω => trunc F (N ω) (B ω) s T (H ω) k x (W ω) := by
  induction k generalizing x W with
  | zero =>
    simp only [trunc]
    exact hh.eval
  | succ k ih =>
    simp only [trunc]
    refine measurable_pick (latest_measurable hn hb hw x) (fun p => ?_) hh.eval
    refine measurable_applyMark hF hb.eval (Measurable.of_eval fun c => ?_) hh.eval _
    refine ih (p.1+c) (fun ω => Ioo s (stamp (N ω) T p)) fun q => ?_
    exact (measurableSet_lt measurable_const (stamp_measurable hn T q)).inter
      (measurableSet_lt (stamp_measurable hn T q) (stamp_measurable hn T p))

theorem flow_causal (hF : Reads F) : Causal (flow F) := by
  intro s T x
  refine ⟨readAt F s T x, ?_, fun _ _ _ => rfl⟩
  apply measurable_stable
  · intro k
    refine trunc_measurable hF measurable_fst.fst measurable_fst.snd measurable_snd
      s T k x (fun _ => Ioc s T) ?_
    exact fun p => stamp_measurable measurable_fst.fst T p measurableSet_Ioc
  · exact measurable_snd.eval

end Measurable

/-- Once the depth exceeds the finite tree, every truncation gives its value. -/
lemma Answer.stabilizes (hy : Answer F n b s h x w y) (hF : Reads F)
    (hn : regular n) (hw : ∀ v ∈ w, s < v ∧ v ≤ T) :
    ∀ᶠ k in atTop, trunc F (stopped n b T).1 (stopped n b T).2 s T h k x w = y := by
  induction hy with
  | @leaf x w no =>
    apply Eventually.of_forall
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      rw [trunc, stopped_latest]
      exact pick_default _ _ fun p hp => no _ hp.1.2.1 (visible_cover hn hp.1)
  | @node x w u a g l v child ih =>
    obtain ⟨p, hp, he, ha, hg⟩ := latest_unique hn (fun r hr => (hw r hr).2)
      l.mem l.fire l.hit l.maximal
    have hit : (stopped n b T).2 p = g := by
      simp only [stopped, ite_eq_left hp.1.1.1, hg]
    have eq : stamp (stopped n b T).1 T p = u := by rw [stamp, arrival_stopped]; exact he
    have hc : ∀ᶠ k in atTop, ∀ c ∈ readers g,
        trunc F (stopped n b T).1 (stopped n b T).2 s T h k (a+c) (Ioo s u) = v c :=
      (eventually_all_finset _).mpr fun c hmem => ih c hmem
        (fun _ hv => ⟨hv.1, hv.2.le.trans (hw _ l.mem).2⟩)
    obtain ⟨k, hk⟩ := eventually_atTop.mp hc
    refine eventually_atTop.mpr ⟨k+1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      rw [trunc, stopped_latest, pick_eq _ _ hp]
      simp only [hit, eq, ha, applyMark, ite_eq_left l.hit]
      exact hF _ _ l.hit _ _ (hk m (Nat.le_of_succ_le_succ hm))

lemma Answer.flow_eq (hy : Answer F n b s h x (Ioc s T) y)
    (hF : Reads F) (hn : regular n) : flow F n b s h T x = y :=
  stable_eq _ (hy.stabilizes hF hn fun _ hv => hv)

lemma flow_answer (hF : Reads F) (hn : good n) (b : Marks) (s : Time)
    (h : Profile A) (T : Time) (x : ℤ) :
    Answer F n b s h x (Ioc s T) (flow F n b s h T x) := by
  obtain ⟨y, hy⟩ := answer_exists F hn b h (s := s) (t := T)
    (w := Ioc s T) (fun _ hv => hv) x
  rw [hy.flow_eq hF hn.1]
  exact hy

end TetrominoDeposition.Graphical
