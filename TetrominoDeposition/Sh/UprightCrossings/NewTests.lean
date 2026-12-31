/-
Le Chen. T:sh-order, I13e–g. D1. Testing a conditioned sample with the enlarged slab
parameter. Book, Chapter 20. Adapts Sh.AnchorCrossings.NewTests.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.OneBox
public import TetrominoDeposition.Sh.UprightCrossings.InputCover
public import TetrominoDeposition.Sh.UprightCrossings.ComposeLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
  {Φ : ℝ → ℝ → ℝ} {q C δ M u : ℝ} {k : ℕ}

lemma Cover.coord {P : (ι → Clock) → V → Prop} {ε : ℝ} (h : p.Cover Θ ν ε P)
    (b : p.Idx) : p.Cover Θ (Measure.pi fun _ : p.Idx => ν) ε (fun X x => P X (x b)) := by
  obtain ⟨E,hm,hb,hl,hs⟩ := h
  have hp := (MeasurePreserving.id Θ).prod (measurePreserving_eval (fun _ : p.Idx => ν) b)
  refine ⟨_ ⁻¹' E,hp.measurable hm,?_,fun X Y hXY x => hl X Y hXY (x b),
    fun X x h => hs X (x b) h⟩
  rw [← preimage_compl,measureReal_def,hp.measure_preimage hm.compl.nullMeasurableSet]
  exact hb

namespace Ready
variable (r : p.Ready μ g Φ q C k δ M u) [Fintype ι] {b : p.Idx}

include r in
lemma single (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core)
    (w : p.BoxTrial μ M ν b) (i : ι) :
    p.Cover Θ ν (C*Real.exp (-u)) (fun X x =>
      Adds (w.pts (X i) x) (X i) (w.f (X i) x) ∧ p.success b (w.f (X i) x).1) := by
  let F := fun v : (ι → Clock) × V => w.f (v.1 i) v.2
  let j := b.1.val
  obtain ⟨ha,hd⟩ := w.law ι hι Θ hΘ
  have hm (j : ι) : Measurable (fun v : (ι → Clock) × V => (v.1 j,v.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hf : Measurable F := w.ch.meas.comp (hm i)
  have hloc : ∀ X Y, p.Same X Y → ∀ x, Agree p.band (F (X,x)).1 (F (Y,x)).1 :=
    fun _ _ h x => Compose.step_agree w.ch (r.fit.region_sub b) (h i) x
  have safe : p.Cover Θ ν 0 (fun X x =>
      Compose.oneSafe (p.region b) w.f (X i) x ∧ (F (X,x)).1 ∈ w.E) := by
    refine Cover.sure (((hm i) (Compose.one_safe_meas w.ch)).inter
      ((measurable_subtypeVal.comp hf) w.meas)) ?_ ?_
    · intro X Y hXY x
      obtain ⟨h₁,h₂,h₃⟩ := r.fit.region_sub b
      refine and_congr (Compose.one_safe_local w.ch ?_ x)
        (Iff.of_eq (w.loc _ _ (F (X,x)).2 (F (Y,x)).2 ?_))
      · exact fun t ht z _ => hXY i t ⟨h₁.trans ht.1,ht.2.trans h₂⟩ z trivial
      · exact fun t ht z _ => hloc X Y hXY x t ⟨h₁.trans ht.1,ht.2.trans h₂⟩ z trivial
    · filter_upwards [ha] with v hv using
        ⟨Compose.one_safe_of_adds w.ch (hv i).1,(hv i).2⟩
  have hmap : (Θ.prod ν).map (fun v => (F v).1) ≤ ENNReal.ofReal (p.density M b) • μ := by
    have hj : Measurable (fun X : ι → Clock => (X i).1) :=
      measurable_subtypeVal.comp (measurable_pi_apply i)
    have h := Measure.map_mono hd hj
    have hjm : Measurable (fun v : (ι → Clock) × V => fun j => w.f (v.1 j) v.2) :=
      .of_eval fun j => w.ch.meas.comp (hm j)
    rw [Measure.map_map hj hjm,
      Measure.map_smul _ hj.aemeasurable,hΘ.marginal i] at h
    exact h
  have h₀ : p.a ≤ p.face j := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) r.fit.hs.le)
  have h₁ : p.face j+p.s ≤ p.a+p.d*p.r := by
    rw [← face_succ]
    exact r.fit.le_end b.1.isLt
  have hw : 1 ≤ u+M*(p.b.H b.2.2)^2 :=
    r.size.level.trans (le_add_of_nonneg_right
      (mul_nonneg (by linarith [r.fit.hC]) (sq_nonneg _)))
  have H := slab_cover r.law r.quiet r.size.base r.fit.hs.le (p.x b.2.1) hw h₀ h₁
    hf hloc hmap (Real.exp_pos _).le
  refine (safe.both H).mono ?_ ?_
  · rw [zero_add,density,mul_left_comm,← Real.exp_add]
    exact le_of_eq (by ring_nf)
  · rintro X x ⟨⟨h₁,h₂⟩,_,_,hc⟩
    refine ⟨Compose.one_adds_of_safe w.ch h₁,w.gain _ (F (X,x)).2 h₂,
      r.an.changed p rfl r.speed r.size b hw (r.reserve b.2.2) ?_⟩
    rw [← r.speed]
    exact hc

include r in
lemma changed (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core)
    (w : ∀ b : p.Idx, p.BoxTrial μ M ν b) :
    p.Cover Θ (Measure.pi fun _ : p.Idx => ν)
      (Fintype.card p.Idx * (Fintype.card ι * (C*Real.exp (-u))))
      (fun X x => ∀ b i,
        Adds ((w b).pts (X i) (x b)) (X i) ((w b).f (X i) (x b)) ∧
        p.success b ((w b).f (X i) (x b)).1) := by
  apply Cover.all
  intro b
  exact (Cover.all (fun i => r.single hι hΘ (w b) i)).coord b

end Ready

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
