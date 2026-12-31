/- Le Chen. J1–J3. Read arrays on every record, including those without finite depth. -/
module

public import TetrominoDeposition.Sh.Swap.Records

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

open Radii
variable {E : Type*} [MeasurableSpace E]

structure Record (s : E → Vacancy.Trial) where
  data : ∃ T A B, ∀ x, (s x).T = T ∧ (s x).A = A ∧ (s x).B = B
  clock : E → Clock
  law : ∃ M : Space, M.Law
  meas : Measurable clock
  eq : ∀ x, (s x).n = counts (clock x)
  cut : Measurable fun x => (s x).o

namespace Record
variable {s : E → Vacancy.Trial} (h : Record s)
include h

lemma reg (x : E) : regular (s x).n := h.eq x ▸ regular_counts (h.clock x)

lemma measN : Measurable fun x => (s x).n := by
  obtain ⟨M,hM⟩ := h.law
  simp only [h.eq]
  exact hM.2.1.1.comp h.meas

lemma measX : Measurable fun x => axis (s x).n := axis_meas.comp h.measN

lemma timeT : Measurable fun x => (s x).T := by
  obtain ⟨T,_,_,hT⟩ := h.data
  simp only [fun x => (hT x).1]
  exact measurable_const

lemma timeR : Measurable fun x => (s x).rest :=
  h.timeT.sub (continuous_real_toNNReal.measurable.comp h.cut.fst)

lemma placed (c : Layer) : Laid fun x => (s x).place c :=
  ⟨measurable_const.sub h.timeR.coe_nnreal_real,measurable_const⟩

lemma startT : Laid fun x => pre (s x).T := Laid.before h.timeT.coe_nnreal_real.neg

lemma source (k : Bool) : ∃ A, ∀ x, (s x).cls k = A := by
  obtain ⟨_,A,B,hs⟩ := h.data
  cases k
  · exact ⟨B,fun x => (hs x).2.2⟩
  · exact ⟨A,fun x => (hs x).2.1⟩

lemma prefixes (k : Bool) {b : E → Layer} (hb : Laid b) (site : E → ℤ)
    (hm : Measurable site) (need : Bool) :
    Scores fun x => {v | ∃ p, path (s x).n (pre (s x).T) (b x) p ∧
      fromList ((s x).cls k) p v ∧ (need = true → p.finish = site x)} := by
  obtain ⟨A,hA⟩ := h.source k
  let p := fun x i => written none (pre (s x).T) (b x) i (axis (s x).n)
  refine ⟨Fin A.size × Text, inferInstance, fun x i =>
    Correct none (p x i.2) (axis (s x).n) ∧ i.2.1 = A.site i.1 ∧
    (need = true → (p x i.2).finish = site x),
    fun i => A.offer i.1 + i.2.2.length, fun i => ?_, fun x v => ?_⟩
  · exact (correct_test h.measX h.startT hb none i.2).inter
      ((test_const _).inter (test_imp (test_const _) (measurableSet_eq_fun
        (site_test (a := fun x => pre (s x).T) (b := b) h.measX none i.2 hb) hm)))
  · simp only [mem_ofPred_eq,hA,Anchor.path,across_iff (axis_regular (h.reg x))]
    constructor
    · rintro ⟨q,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,he⟩
      exact ⟨(j,i),⟨hi,hj,he⟩,by simp [pay,written]⟩
    rintro ⟨⟨j,i⟩,⟨hi,hj,he⟩,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,⟨j,hj,by simp [pay,written]⟩,he⟩

lemma best (k : Bool) : Measurable fun x => (s x).best k := by
  have hh := (h.prefixes k (Laid.const (post 0)) (fun _ => 0) measurable_const false).price
  simp only [Bool.false_eq_true,false_implies,and_true] at hh
  exact hh

lemma entries (c : Layer) (k : Bool) (i : ℤ) :
    Scores fun x => {v | ∃ p, path (s x).n (pre (s x).T) ((s x).place c) p ∧
      fromList ((s x).cls k) p v ∧ p.finish = (s x).o.2 + i} := by
  simpa only [true_implies] using h.prefixes k (h.placed c) _ (h.cut.snd.add_const i) true

lemma exits (c : Layer) (i : ℤ) :
    Scores fun x => {v | ∃ p, path (s x).n ((s x).place c) (post 0) p ∧
      p.start = (s x).o.2 + i ∧ v = pay p} := by
  let p := fun x j => written none ((s x).place c) (post 0) j (axis (s x).n)
  refine ⟨Text,inferInstance,fun x j =>
    Correct none (p x j) (axis (s x).n) ∧ j.1 = (s x).o.2 + i,
    fun j => (j.2.length : ℝ),fun j => ?_, fun x v => ?_⟩
  · exact (correct_test h.measX (h.placed c) (Laid.const _) none j).inter
      (measurableSet_eq_fun measurable_const (h.cut.snd.add_const i))
  · simp only [mem_ofPred_eq,Anchor.path,across_iff (axis_regular (h.reg x))]
    constructor
    · rintro ⟨q,⟨j,hj,rfl⟩,hs,rfl⟩
      exact ⟨j,⟨hj,hs⟩,by simp [pay,written]⟩
    rintro ⟨j,⟨hj,hs⟩,rfl⟩
    exact ⟨_,⟨j,hj,rfl⟩,hs,by simp [pay,written]⟩

end Record

lemma shifts {S U : ℤ → E → Set ℝ} (h : ∀ i, Scores (S i)) (g : ∀ i, Scores (U i))
    (V : Set ℤ) :
    MeasurableSet {x | ∃ a : ℝ, ∀ i ∈ V, Anchor.top (S i x) ≠ ⊥ ∧
      Anchor.top (U i x) = Anchor.top (S i x) + ↑a} := by
  rcases V.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp
  let d := fun x => sSup (U j x) - sSup (S j x)
  have eq (x : E) (i : ℤ) (a : ℝ) :
      (Anchor.top (S i x) ≠ ⊥ ∧ Anchor.top (U i x) = Anchor.top (S i x) + ↑a) ↔
      (S i x).Nonempty ∧ (U i x).Nonempty ∧ sSup (U i x) - sSup (S i x) = a := by
    by_cases hs : (S i x).Nonempty <;> by_cases hu : (U i x).Nonempty <;>
      simp [Anchor.top,hs,hu,sub_eq_iff_eq_add',← WithBot.coe_add]
  simp only [eq]
  have fix (x : E) : (∃ a : ℝ, ∀ i ∈ V, (S i x).Nonempty ∧ (U i x).Nonempty ∧
      sSup (U i x) - sSup (S i x) = a) ↔
      ∀ i ∈ V, (S i x).Nonempty ∧ (U i x).Nonempty ∧ sSup (U i x) - sSup (S i x) = d x := by
    constructor
    · rintro ⟨a,ha⟩
      exact (show d x = a from (ha j hj).2.2).symm ▸ ha
    · exact fun ha => ⟨_,ha⟩
  simp only [fix]
  exact test_forall fun i => test_imp (test_const _) ((h i).present.inter
    ((g i).present.inter (measurableSet_eq_fun ((g i).price.sub (h i).price)
      ((g j).price.sub (h j).price))))

lemma arrays_meas {s u : E → Vacancy.Trial} (hs : Record s) (hu : Record u)
    (V : Vacancy.Windows) : MeasurableSet {x | Trial.Arrays V (s x) (u x)} :=
  (test_forall fun k => shifts (hs.entries V.lo k) (hu.entries V.lo k) V.first).inter
    (shifts (hs.exits V.hi) (hu.exits V.hi) V.second)

end TetrominoDeposition.Sh.Swap
