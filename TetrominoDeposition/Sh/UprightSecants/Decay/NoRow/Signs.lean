/-
Le Chen. I4b, following SQ1 Q5d(c). Testing the two signs and reflecting stationary
input. Adapted from this project’s Ages modules, GapSignsTest, GapSignsReflect, GapSigns,
GapMirror. Adapted from Sh/Decay/NoRow/Signs.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Flat
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Tests
public import TetrominoDeposition.Cell.ReflectInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

section

namespace Signs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

def signed (X : Diagram Ω) (a t W : ℝ) (f : ℝ → ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q}

def event (w : Window) (W : ℝ) (f : ℝ → ℝ) (pos : Bool) : Set AnchorField :=
  {Z | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    0 ≤ (Z y w).1 (x-y) ∧ f (|(x:ℝ)-y|) < (Z y w).1 (x-y)}

lemma event_meas (w : Window) (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    MeasurableSet (event w W f pos) := by
  simp only [event,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  have hm : Measurable (fun Z : AnchorField => (Z y w).1 (x-y)) :=
    measurable_id.eval.eval.fst.eval
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((measurableSet_le measurable_const hm).inter
      (measurableSet_lt measurable_const hm))))

lemma event_neg {w : Window} {W : ℝ} {f : ℝ → ℝ} {pos : Bool} {Z : AnchorField}
    (h : Z ∈ event w W f pos) : reflectField Z ∈ event w W f (!pos) := by
  obtain ⟨x,y,hx,hy,hs,he,hq⟩ := h
  refine ⟨-x,-y,by simpa using hx,by simpa using hy,?_,?_,?_⟩
  · cases pos <;> simpa using hs
  · simpa only [reflectField,neg_neg,neg_sub_neg,neg_sub] using he
  · simpa only [reflectField,neg_neg,Int.cast_neg,neg_sub_neg,neg_sub,abs_sub_comm (y:ℝ)] using hq

lemma signed_eq (X : Diagram Ω) (a t W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    signed X a t W f pos = X.future a ⁻¹' event (initialWindow (X.physical t)) W f pos := by
  ext ω
  have he (x y : ℤ) (q : ℝ) : X.HasScore a t 0 x y ω q ↔
      0 ≤ q ∧ pairValue (3/4) (X.N ω) (X.slab a t) x y = q := by
    simp only [HasScore,slabWeight,zero_mul,add_zero,exists_eq_right']
    exact Anchor.pair_coe (by constructor <;> norm_num)
  simp only [signed,event,mem_ofPred_eq,mem_preimage,he,future,anchorField,
    add_sub_cancel,slab]
  constructor
  · rintro ⟨x,y,hx,hy,hs,_,⟨hk,rfl⟩,hi⟩
    exact ⟨x,y,hx,hy,hs,hk,hi⟩
  · rintro ⟨x,y,hx,hy,hs,hk,hi⟩
    exact ⟨x,y,hx,hy,hs,_,⟨hk,rfl⟩,hi⟩

end Signs

open Signs

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

lemma future_laws (X : Diagram Ω) (a : ℝ) :
    IdentDistrib (X.future a) (fun ω => anchorField (3/4) (X.N ω)) X.law X.law :=
  (Anchor.anchorLaws (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).2.1 _

lemma gap_signs_null (_hk : X.KernelInput) (_ha : 0 ≤ a) (_ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    NullMeasurableSet {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q}
      X.law := by
  change NullMeasurableSet (signed X a t W f pos) X.law
  rw [signed_eq]
  exact ((X.future_laws a).aemeasurable_fst.nullMeasurableSet_preimage (event_meas _ _ _ _))

lemma gap_signs (_hk : X.KernelInput) (_ha : 0 ≤ a) (_ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} =
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      y ≤ x ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} := by
  change X.law.real (signed X a t W f pos) = X.law.real (signed X 0 t W f true)
  rw [signed_eq,signed_eq]
  apply congrArg ENNReal.toReal
  refine ((X.future_laws a).measure_mem_eq (event_meas _ _ _ _)).trans
    (Eq.trans ?_ ((X.future_laws 0).measure_mem_eq (event_meas _ _ _ _)).symm)
  cases pos with
  | true => rfl
  | false =>
    have hr := (Anchor.anchorLaws (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).2.2.1
    refine Eq.trans ?_ (hr.measure_mem_eq (event_meas _ _ _ _))
    congr 1
    ext ω
    exact ⟨fun h => event_neg (pos := false) h,fun h => by
      have hh := event_neg (pos := true) h
      have he (Z : AnchorField) : reflectField (reflectField Z) = Z := by
        funext z w
        simp [reflectField]
      rw [he] at hh
      exact hh⟩

lemma gap_signs_bound (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} ≤
    2 * X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
      (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q} := by
  have hs (s : ℝ) (hs : 0 ≤ s) (b : Bool) :
      X.law.real (signed X s t W f b) = X.law.real (signed X 0 t W f true) :=
    gap_signs hk hs ht W f b
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le
    (signed X a t W f true) (signed X a t W f false)).trans ?_)
  · rintro ω ⟨x,y,hx,hy,hq⟩
    rcases le_total y x with h | h
    · exact .inl ⟨x,y,hx,hy,h,hq⟩
    · exact .inr ⟨x,y,hx,hy,h,hq⟩
  · rw [hs a ha true,hs a ha false,gap_signs hk le_rfl ht W f pos,two_mul]
    exact le_rfl

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private def reversed (X : Diagram Ω) : Diagram Ω :=
  { X with
    N := reflectCounts ∘ X.N
    clocks := Anchor.reflect_clocks X.clocks }

private lemma mirror_law (X : Diagram Ω) (ν : Measure (Profile ℝ)) (t : ℝ) :
    IdentDistrib (fun z : Profile ℝ × Ω =>
      (reversed X).evolve t z.1 z.2 0 - z.1 0 - t*X.speed 0)
      (X.current t 0) (ν.prod X.law) (ν.prod X.law) := by
  have hr := Anchor.reflect_same X.clocks
  have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
  have hd : IdentDistrib
      (Prod.map (id : Profile ℝ → Profile ℝ) (fun ω =>
        reflectCounts (X.N ω)))
      (Prod.map id X.N)
      (ν.prod X.law) (ν.prod X.law) := by
    refine ⟨hid.prodMap hr.aemeasurable_fst,hid.prodMap hr.aemeasurable_snd,?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_snd,hr.map_eq]
  have hm : Measurable (fun z => X.profileFlow t 0 z - z.1 0 - t*X.speed 0) :=
    ((X.profileFlow_measurable t 0).sub measurable_fst.eval).sub measurable_const
  exact hd.comp hm

private lemma mirror_score {ω : Ω} {t q : ℝ} {x : ℤ} (hp : X.HasScore 0 t 0 x 0 ω q) :
    (reversed X).HasScore 0 t 0 (-x) 0 ω q := by
  obtain ⟨k,hk,rfl⟩ := hp
  refine ⟨k,?_,?_⟩
  · apply (Anchor.pair_coe (w := X.slab 0 t) (n := reflectCounts (X.N ω))
      (x := -x) (y := 0) (by constructor <;> norm_num)).mpr
    rw [Anchor.pair_reflect,neg_neg,neg_zero]
    exact (Anchor.pair_coe (w := X.slab 0 t) (by constructor <;> norm_num)).mp hk
  · simp only [zero_mul,add_zero]

lemma mirror (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) (n : ℕ) :
    ∃ J : Profile ℝ × Ω → ℝ, Integrable J (ν.prod X.law) ∧
      (∫ z, J z ∂(ν.prod X.law)) = 0 ∧
      (∀ u : ℝ, (ν.prod X.law).real {z | J z < u} = (ν.prod X.law).real {z | Y.gain n z < u}) ∧
      ∀ᵐ ω ∂X.law, ∀ P : Profile ℝ, P 0 = 0 → ∀ x : ℤ, ∀ q,
        X.HasScore 0 (Y.time n) 0 x 0 ω q →
        P (-x) + (q - Y.time n * X.speed 0) ≤ J (P,ω) := by
  have hd := mirror_law X ν (Y.time n)
  obtain ⟨hi,hm⟩ := (G.inv.2 (Y.time n) (zero_le_one.trans (Y.one n))).2 0
  refine ⟨_,hd.integrable_iff.mpr hi,hd.integral_eq.trans hm,fun u => ?_,?_⟩
  · exact congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_Iio (a:=u)))
  · filter_upwards [Anchor.anchorReader.2 Ω X.law (reversed X).N (reversed X).clocks] with ω hω
    intro P hP x q hq
    have hh := (evolve_output G.line hω.1 hω.2 (Y.time n) P 0).1 _ _ (mirror_score hq)
    rw [hP,sub_zero,← add_sub_assoc]
    exact sub_le_sub hh le_rfl

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
