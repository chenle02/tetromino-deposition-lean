/-
Le Chen. T:sh-order, I13e–g. D3. The closed tube is detected at countably many ordinary
layers. Book, Chapter 20. Adapts Sh.AnchorCrossings.ReaderTube.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ReaderEdges
public import TetrominoDeposition.Shells.Lines.LineMeas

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

open Graphical (test_forall test_imp)
open Interior (certTimes certTimes_finite certTimes_mem)

variable {q : Strip} {Y : AxisZ} {p : History}

/-- A layer outside the countable grid is approached from below
without crossing any post of the path. -/
private lemma approach (hY : RegularAxis Y) (hp : p.Valid Y none)
    (ha : time p.first ∈ times q Y) {c : Layer} (hc : p.On none c)
    (ht : time c ∉ times q Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, p.On none (cut q j Y) ∧ p.site (cut q j Y) = p.site c ∧
      dist (time (cut q j Y)) (time c) < ε := by
  have hn : time c ∉ certTimes p := by
    rintro ⟨d,hd,he⟩
    obtain ⟨_,e,hl⟩ := Selected.action_before hp d hd
    exact ht (he ▸ launch_time q hY hl)
  have hlt : time p.first < time c :=
    (ordered_time hc.2.1).lt_of_ne (fun he => ht (he ▸ ha))
  obtain ⟨x,hx,hx',hs⟩ := gap_left (certTimes_finite p) hn
    (max_lt hlt (sub_lt_self _ hε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  have hxc : before x ≤ c := earlier_time hx'
  refine ⟨(false,.inr (.inl x)),⟨.inl rfl,earlier_time h₁,hxc.trans hc.2.2⟩,?_,?_⟩
  · refine Selected.trace_idle (b := before x) (c := c) ⟨hxc,le_rfl⟩ ?_
    intro d hd h
    exact (hs _ (certTimes_mem hd) (ordered_time h.1)).not_ge (ordered_time h.2)
  · change dist (x:ℝ) (time c) < ε
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

def testTube (q : Strip) (l : Datum) (e : ℝ) (p : History) (Y : AxisZ) : Prop :=
  ∀ j, p.first ≤ cut q j Y → cut q j Y ≤ p.last →
    |((p.site (cut q j Y) : ℝ)-q.z)/q.S.W q.r -
      l.at q.d ((time (cut q j Y)-q.a)/q.r)| ≤ e

lemma testTube_iff (hY : RegularAxis Y) (hp : p.Valid Y none)
    (ha : time p.first ∈ times q Y) {l : Datum} {e : ℝ} :
    testTube q l e p Y ↔ q.tube l e p := by
  refine ⟨fun h c hc => ?_,fun h j hx hy => h _ ⟨cut_layer q j Y,hx,hy⟩⟩
  by_cases ht : time c ∈ times q Y
  · obtain ⟨j,hj⟩ := cut_of_time q hc.1 ht
    rw [← hj] at hc ⊢
    exact h j hc.2.1 hc.2.2
  let f (t : ℝ) := |((p.site c : ℝ)-q.z)/q.S.W q.r - l.at q.d ((t-q.a)/q.r)|
  have hf : Continuous f := by
    unfold f Datum.at
    fun_prop
  change f (time c) ≤ e
  by_contra! he
  obtain ⟨ε,hε,hfε⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := time c))
    (f (time c)-e) (sub_pos.mpr he)
  obtain ⟨j,hj,hs,hd⟩ := approach hY hp ha hc ht hε
  have hu : f (time (cut q j Y)) ≤ e := by
    have h₁ := h j hj.2.1 hj.2.2
    rw [hs] at h₁
    exact h₁
  have h₂ := hfε hd
  rw [Real.dist_eq,abs_lt] at h₂
  linarith [h₂.1]

variable {M : Type} [MeasurableSpace M]

lemma testTube_meas (q : Strip) (a b : Mark) (i : Script) (e : ℝ)
    {Z : M → AxisZ} (hZ : Measurable Z) {l : M → Datum} (hl : Measurable l) :
    MeasurableSet {w | testTube q (l w) e (path q a b i (Z w)) (Z w)} := by
  refine test_forall fun j =>
    test_imp (hZ ((cut_meas q a).le (cut_meas q j))) <|
    test_imp (hZ ((cut_meas q j).le (cut_meas q b))) ?_
  have hx : Measurable (fun w => ((path q a b i (Z w)).site (cut q j (Z w)) : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n:ℝ))).comp
      ((path_site q a b i (cut_meas q j)).comp hZ)
  have ht : Measurable (fun w => time (cut q j (Z w))) := (cut_meas q j).1.comp hZ
  refine measurableSet_le ?_ measurable_const
  unfold Datum.at
  fun_prop

lemma site_meas (q : Strip) (t : ℝ) {l : M → Datum} (hl : Measurable l) :
    Measurable (fun w => q.site (l w) t) :=
  measurable_const.add (Lines.round_meas (((Lines.at_meas q.d t).comp hl).const_mul _))

end TetrominoDeposition.Sh.Upright.Crossing.Reader
