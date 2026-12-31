/- Le Chen. X1b. Real-age and price readers on the full product, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Arrays
public import TetrominoDeposition.Sh.VacancyLaws.Merger

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Exchange.PriceIdentity MeasureTheory
open CuttingPlanarity
namespace Observe

variable {E : Type*} [MeasurableSpace E] {G : Set E}

abbrev Trial := Counts × ℝ × ℝ
def zone (T : Time) : Set Trial := {z | good z.1 ∧ z.2.1 ∈ Icc 0 (T : ℝ)}
def tag (T : Time) (s : ℝ) : Face :=
  if s.toNNReal = 0 then (T,false) else (T-s.toNNReal,true)

lemma layer_tag (T : Time) (s : ℝ) : layer (tag T s) = face T s.toNNReal := by
  unfold tag face
  split <;> rfl

lemma meas_tag (T : Time) : Measurable (tag T) := by
  have h := continuous_real_toNNReal.measurable
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const
    ((measurable_const.sub h).prodMk measurable_const)

lemma face_span (T : Time) (s : ℝ) : IsLayer none (face T s.toNNReal) ∧
    face T s.toNNReal ∈ Icc (pre T) (post 0) := by
  unfold face
  split
  · exact ⟨pre_layer _ _,le_rfl,(whole T).2.2.1⟩
  exact ⟨post_layer _ _,(span_pre tsub_le_self).2.2.1.trans (pre_le_post _),post_zero _⟩

def field (T : Time) (A B : Sources) (z : Trial) := atAge z.1 T A B z.2.1

def scan (T : Time) (A B : Sources) (sep : Separated A B) (ht : 0 < T)
    (ha : AnchorVacancy) : Scan (zone T) (field T A B) := by
  let P : Trial → Probe.Input := fun z => (z.1,(T,false),tag T z.2.1,tag T z.2.1)
  let Q : Trial → Probe.Input := fun z => (z.1,tag T z.2.1,(0,true),(0,true))
  have hp : Measurable P := by
    have m : Measurable (fun z : Trial => tag T z.2.1) := (meas_tag T).comp measurable_snd.fst
    exact measurable_fst.prodMk (measurable_const.prodMk (m.prodMk m))
  have hq : Measurable Q := measurable_fst.prodMk
    (((meas_tag T).comp measurable_snd.fst).prodMk measurable_const)
  have hs (z : Trial) : Span (Probe.lo (Q z)) (Probe.hi (Q z)) := by
    change Span (layer (tag T z.2.1)) (post 0)
    rw [layer_tag]
    exact ⟨(face_span T _).1,post_layer _ _,(face_span T _).2.2,le_rfl⟩
  have he (z : Trial) (h : z ∈ zone T) : Regular (field T A B z) :=
    ((ha.2 z.1 h.1 T ht A B sep).1 _ (face_span T z.2.1).1 (face_span T _).2).2.2.1
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun z h => (he z h).1,fun z h => (he z h).2.1⟩
  · apply (readArrival (G := zone T) hp (fun _ h => h.1) A i).congr
    intro z _
    simp only [Probe.lo,Probe.hi,P,layer_tag]; rfl
  · apply (readArrival (G := zone T) hp (fun _ h => h.1) B i).congr
    intro z _
    simp only [Probe.lo,Probe.hi,P,layer_tag]; rfl
  · apply (readCont (G := zone T) hq (fun _ h => h.1) (fun z _ => hs z) i).congr
    intro z _
    simp only [Probe.lo,Probe.hi,Q,layer_tag]; rfl

variable {T : Time}

lemma toVersion {f : Counts → ℝ → ℝ → ℝ} {g : Trial → ℝ}
    (hg : Measurable g) (he : ∀ z ∈ zone T, g z = f z.1 z.2.1 z.2.2) : Version T f :=
  ⟨g,hg,fun n hn s hs b => he (n,s,b) ⟨hn,hs⟩⟩

lemma toScore {f : Counts → ℝ → ℝ → WithBot ℝ}
    (w : RWbMeas (zone T) (fun z => f z.1 z.2.1 z.2.2)) : ScoreVersion T f := by
  refine ⟨toVersion (g := fun z => if z ∈ w.botS then 1 else 0) (Measurable.ite w.bot_meas (measurable_const (a := (1:ℝ)))
     (measurable_const (a := (0:ℝ)))) ?_,toVersion w.val_meas (fun z h => (w.val_eq z h).symm)⟩
  intro z hz
  simp only [w.bot_iff z hz]

lemma subVersion {f g : Counts → ℝ → ℝ → ℝ} (hf : Version T f) (hg : Version T g) :
    Version T (fun n s b => f n s b - g n s b) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨d,hd,ed⟩ := hg
  exact ⟨_,ha.sub hd,by intro n hn s hs b; rw [Pi.sub_apply,ea n hn s hs,ed n hn s hs]⟩

lemma sumVersion {f : ℤ → Counts → ℝ → ℝ → ℝ} (hf : ∀ i, Version T (f i))
    (fin : ∀ z ∈ zone T, ∃ S : Finset ℤ, ∀ i ∉ S, f i z.1 z.2.1 z.2.2 = 0) :
    Version T (fun n s b => ∑' i, f i n s b) := by
  choose a ha ea using hf
  let v := fun k : ℕ => fun z => ∑ i ∈ Finset.Icc (-(k:ℤ)) k, a i z
  have hv (k : ℕ) : Measurable (v k) := Finset.measurable_fun_sum _ (fun i _ => ha i)
  refine toVersion (RWbMeas.limValR_meas hv) ?_
  intro z hz
  obtain ⟨S,hs⟩ := fin z hz
  have he : ∃ k : ℕ, ∀ l ≥ k, v l z = ∑' i, f i z.1 z.2.1 z.2.2 := by
    refine ⟨S.sup Int.natAbs,?_⟩
    intro l hl
    unfold v
    simp only [show ∀ i, a i z = f i z.1 z.2.1 z.2.2 from fun i => ea i _ hz.1 _ hz.2 _]
    symm
    apply tsum_eq_sum
    intro i hi
    apply hs
    intro hx
    have hle := (Finset.le_sup (f := Int.natAbs) hx).trans hl
    exact hi (Finset.mem_Icc.mpr (by omega))
  exact RWbMeas.limValR_eq he

end Observe

end TetrominoDeposition.Sh.Vacancy
