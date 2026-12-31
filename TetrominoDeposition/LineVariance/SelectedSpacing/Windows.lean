/-
Le Chen. T:line-variance, L:jar-spacing. Backward words on the three intervals, Chapter 13. Adapted
from this development's Cell/WindowWordsClosure and its inputs (WindowHistogram, WordWeights,
BackwardLabels, StreamAtom, WindowFiber, WindowLaw, Translations). Use Ring.readRow_law as in
Ring/SplitRanks to read each mark at the actual anchor and ordinal.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.SpacingTarget
public import TetrominoDeposition.Cell.WindowWordsClosure
public import TetrominoDeposition.Ring.SplitRanks

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

open Cell (bitShift bitShift_inj independent_test)
open Cell.Competition (keyAt chosen combined chosen_meas combined_meas chunk chunk_length
  chunk_split countTriple triple_eq incrementTriple triple_meas three_counts)

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {n : Counts} {μ : Measure Mark}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Ring.Letter L}

omit [IsProbabilityMeasure P] in
lemma shifted_inputs (h : Inputs μ P N B) (d : ℤ) :
    Inputs μ P (fun ω => shift d (N ω)) (fun ω => B ω ∘ bitShift d) := by
  obtain ⟨⟨hm, hr, hi, hj, hl⟩, hb, hn, hu, hv⟩ := h
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have hg : Measurable (fun b : Marks => b ∘ bitShift d) :=
    Measurable.of_eval fun p => measurable_pi_apply (bitShift d p)
  exact ⟨⟨hf.comp hm, hr.mono fun ω hw i => hw (i+d),
      hi.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel), fun i => hj (i+d),
      fun i => hl (i+d)⟩, hg.comp hb, hn.comp hf hg, hu.precomp (bitShift_inj d),
      fun p => hv (bitShift d p)⟩

def letters (A : ℕ → ZMod L) (b : Marks) (k : ℕ) : Ring.Letter L :=
  (A k, b (keyAt A k))

/-- Read row i.val at index equal to the number of preceding occurrences of i. -/
lemma letters_law [IsProbabilityMeasure μ] (L : ℕ) [NeZero L] (h : Inputs μ P N B) :
    let K := combined L ∘ N
    let X := fun ω => letters (chosen L (N ω)) (B ω)
    Measurable K ∧ Ring.IID P (Ring.letterLaw L μ) X ∧ IndepFun K X P := by
  let rows := fun b : Marks => fun r : ZMod L × ℕ => b (r.1.val, r.2)
  have mr : Measurable rows := Measurable.of_eval fun r => measurable_pi_apply ((r.1.val:ℤ),r.2)
  have inj : Injective (fun r : ZMod L × ℕ => ((r.1.val : ℤ), r.2)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (ZMod.val_injective L (Int.ofNat_injective e₁)) e₂
  obtain ⟨ha,ia⟩ := Ring.uniform_anchors L h
  obtain ⟨hb,ib⟩ := Ring.readRow_law h.1.1 (chosen_meas L) (mr.comp h.2.1)
    (h.2.2.2.1.precomp inj) (fun r => h.2.2.2.2 (r.1.val,r.2))
    (h.2.2.1.comp measurable_id mr)
  have mk := (combined_meas L).comp h.1.1
  exact ⟨mk, Ring.split_join mk ha hb ia
    (ib.comp ((combined_meas L).prodMk (chosen_meas L)) measurable_id)⟩

omit [NeZero L] in
lemma label_histogram (A : ℕ → ZMod L) (B : Marks) (m : ℕ) (i : ZMod L) :
    ((((List.range m).map (letters A B)).reverse).filter fun z => z.1 == i).length =
      ((Finset.range m).filter fun k => A k = i).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.reverse_append,Finset.range_add_one,
      Finset.filter_insert]
    by_cases he : A m = i
    · have hn : m ∉ (Finset.range m).filter (fun k => A k = i) := by simp
      rw [ite_eq_left he,Finset.card_insert_of_notMem hn]
      simpa [letters,he] using congrArg Nat.succ ih
    · rw [ite_eq_right he]
      simpa [letters,he] using ih

lemma split_word (hn : regular n) (B : Marks) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) :
    let R := windowWord d L n B
    R 0 T = R t T ++ R s t ++ R 0 s := by
  let C := Ring.sites L (shift d n)
  let X := letters (Ring.anchor C) (B ∘ bitShift d)
  have hz : Ring.total C 0 = 0 := Finset.sum_eq_zero fun i _ => (hn (i.val+d)).1
  have e := chunk_split X (Ring.total C) (Ring.total_mono L (regular_shift hn d)) hz hst htT
  change chunk X (Ring.total C 0) (Ring.total C T - Ring.total C 0) = _
  rw [hz,Nat.sub_zero]
  exact e

lemma full_histogram (hn : regular n) (B : Marks) (d : ℤ) (t : Time) (i : ZMod L) :
    ((windowWord d L n B 0 t).filter fun z => z.1 == i).length = n (i.val+d) t := by
  have hz : Ring.total (Ring.sites L (shift d n)) 0 = 0 :=
    Finset.sum_eq_zero fun j _ => (hn (j.val+d)).1
  simp only [windowWord,hz,Nat.sub_zero,zero_add]
  exact (label_histogram (chosen L (shift d n)) (B ∘ bitShift d) _ i).trans
    (Ring.histogram (regular_shift hn d) t i).symm

lemma window_histogram (hn : regular n) (B : Marks) (d : ℤ) (hst : s ≤ t) (i : ZMod L) :
    ((windowWord d L n B s t).filter fun z => z.1 == i).length =
      n (i.val+d) t - n (i.val+d) s := by
  have h := full_histogram hn B d t i
  have e := split_word hn B d L hst le_rfl
  dsimp only at e
  have hz : windowWord d L n B t t = [] := by simp [windowWord]
  rw [hz,List.nil_append] at e
  rw [e,List.filter_append,List.length_append,full_histogram hn] at h
  omega

def wordMass (μ : Measure Mark) (h : Time) (w : List (Ring.Letter L)) : ℝ :=
  Real.exp (-((L:ℝ)*h)) * (h:ℝ)^w.length / w.length.factorial *
    (w.map fun z => μ.real {z.2}).prod

lemma label_weight (μ : Measure Mark) [IsProbabilityMeasure μ] (z : Ring.Letter L) :
    (Ring.letterLaw L μ).real {z} = μ.real {z.2} / (L:ℝ) := by
  obtain ⟨i,e⟩ := z
  rw [measureReal_def,Ring.letterLaw,← singleton_prod_singleton,Measure.prod_prod,uniformOn_univ,
    Measure.count_singleton,ZMod.card,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_natCast,← measureReal_def]

  simp [div_eq_mul_inv,mul_comm]

def labelWeight (μ : Measure Mark) (U : List (Ring.Letter L)) : ℝ :=
  (U.map fun z => (Ring.letterLaw L μ).real {z}).prod

lemma labelWeight.append (μ : Measure Mark) (U V : List (Ring.Letter L)) :
    labelWeight μ (U ++ V) = labelWeight μ U * labelWeight μ V := by
  simp [labelWeight]

lemma labelWeight.value (μ : Measure Mark) [IsProbabilityMeasure μ] (U : List (Ring.Letter L)) :
    labelWeight μ U =
      (U.map fun z => μ.real {z.2}).prod / (L:ℝ)^U.length := by
  induction U with
  | nil => simp [labelWeight]
  | cons z U ih =>
    rw [show labelWeight μ (z::U) = (Ring.letterLaw L μ).real {z} * labelWeight μ U by
      simp [labelWeight],ih,label_weight]
    rw [List.length_cons,pow_succ,List.map_cons,List.prod_cons,div_mul_div_comm,mul_comm (L:ℝ)]

lemma word_mass_factor (μ : Measure Mark) [IsProbabilityMeasure μ] (s : Time) (U : List (Ring.Letter L)) :
    (poissonMeasure (L*s)).real {U.length} * labelWeight μ U = wordMass μ s U := by
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [poissonMeasure_real_singleton,labelWeight.value,wordMass,NNReal.coe_mul,
    NNReal.coe_natCast,mul_pow]
  field_simp

def back (m : ℕ) (x : ℕ → Ring.Letter L) : Fin m → Ring.Letter L := fun i => x i.rev.val

omit [NeZero L] in
lemma back_list (m : ℕ) (x : ℕ → Ring.Letter L) :
    List.ofFn (back m x) = ((List.range m).map x).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  simp [List.getElem_reverse,back,Fin.rev, Nat.sub_sub, Nat.add_comm]

omit [NeZero L] in
lemma back_meas (m : ℕ) : Measurable (back (L := L) m) :=
  Measurable.of_eval fun i => measurable_pi_apply i.rev.val

omit [IsProbabilityMeasure P] in
lemma back_law (h : Ring.IID P (Ring.letterLaw L μ) X) (m : ℕ) :
    HasLaw (back m ∘ X) (Measure.pi fun _ : Fin m => Ring.letterLaw L μ) P := by
  have hi : iIndepFun (fun j : Fin m => fun ω => X ω j.rev.val) P :=
    h.2.1.precomp (g := fun j : Fin m => j.rev.val)
      (Fin.val_injective.comp Fin.rev_involutive.injective)
  exact hi.hasLaw_pi (fun j => h.2.2 j.rev.val)

omit [NeZero L] in
lemma back_eq (Y : ℕ → Ring.Letter L) (U : List (Ring.Letter L)) :
    chunk Y 0 U.length = U ↔ back U.length Y = U.get := by
  rw [← List.ofFn_inj, List.ofFn_get, back_list]
  simp [chunk]

omit [IsProbabilityMeasure P] in
lemma word_atom [IsProbabilityMeasure μ] (hx : Ring.IID P (Ring.letterLaw L μ) X) (U : List (Ring.Letter L)) :
    P.real ((back U.length ∘ X) ⁻¹' {U.get}) = labelWeight μ U := by
  have : IsProbabilityMeasure (Ring.letterLaw L μ) := by
    unfold Ring.letterLaw
    infer_instance
  have hm := back_law hx U.length
  rw [measureReal_def,← Measure.map_apply_of_aemeasurable hm.aemeasurable
    (measurableSet_singleton _),hm.map_eq,Measure.pi_singleton,ENNReal.toReal_prod,
    ← Fin.prod_ofFn]
  have he := List.ofFn_getElem_eq_map U (fun z => (Ring.letterLaw L μ).real {z})
  exact congrArg List.prod he

lemma group_meas [MeasurableSpace (List (Ring.Letter L))] (hx : Measurable X) (a b : Ω → ℕ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => chunk (X ω) (a ω) (b ω)) := by
  have hc : ∀ j k : ℕ, Measurable fun ω => chunk (X ω) j k := by
    intro j k
    let F : Ω → Fin k → Ring.Letter L := fun ω => back k (fun i => X ω (j+i))
    have hf : Measurable F := (back_meas k).comp (Measurable.of_eval fun _ => hx.eval)
    have he : (fun ω => chunk (X ω) j k) = (fun x : Fin k → Ring.Letter L => List.ofFn x) ∘ F := by
      funext ω
      exact (back_list k (fun i => X ω (j+i))).symm
    rw [he]
    exact (measurable_of_countable _).comp hf
  have hh : Measurable (fun z : Ω × (ℕ × ℕ) => chunk (X z.1) z.2.1 z.2.2) :=
    measurable_from_prod_countable_left fun p => hc p.1 p.2
  exact hh.comp (measurable_id.prodMk (ha.prodMk hb))

def takeWindow (R : Time → ℕ) (X : ℕ → Ring.Letter L) (s t : Time) :=
  chunk X (R s) (R t-R s)

omit [NeZero L] in
lemma window_fiber (R : Time → ℕ) (Y : ℕ → Ring.Letter L) (hm : Monotone R) (hz : R 0 = 0)
    (hst : s ≤ t) (htT : t ≤ T) (U V W : List (Ring.Letter L)) :
    (takeWindow R Y t T = U ∧ takeWindow R Y s t = V ∧ takeWindow R Y 0 s = W) ↔
    incrementTriple s t T R = countTriple W.length V.length U.length ∧
    back (U ++ V ++ W).length Y = (U ++ V ++ W).get := by
  have e := chunk_split Y R hm hz hst htT
  rw [triple_eq,← back_eq]
  unfold takeWindow
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    simp only [chunk_length,List.length_append]
    have hs := hm hst
    have ht := hm htT
    rw [show R T - R t + (R t - R s) + (R s - R 0) = R T by omega]
    exact ⟨by simp,e⟩
  · rintro ⟨⟨hs,ht,hu⟩,he⟩
    have hl : (U ++ V ++ W).length = R T := by
      have h₁ := hm hst
      have h₂ := hm htT
      rw [List.length_append,List.length_append]
      omega
    rw [hl,e] at he
    obtain ⟨hUV,hW⟩ := List.append_inj' he (by rw [chunk_length,hs])
    exact ⟨(List.append_inj hUV (by rw [chunk_length,hu])).1,
      (List.append_inj hUV (by rw [chunk_length,hu])).2,hW⟩

lemma takeWindow_meas [MeasurableSpace (List (Ring.Letter L))] (hk : Measurable K) (hx : Measurable X)
    (s t : Time) : Measurable (fun ω => takeWindow (K ω) (X ω) s t) :=
  group_meas hx _ _ hk.eval (hk.eval.sub hk.eval)

lemma block_law [IsProbabilityMeasure μ] (L : ℕ) [NeZero L] (h : Inputs μ P N B)
    (hst : s ≤ t) (htT : t ≤ T) (U V W : List (Ring.Letter L)) :
    let K := combined L ∘ N
    let X := fun ω => letters (chosen L (N ω)) (B ω)
    let F := fun a b ω => takeWindow (K ω) (X ω) a b
    P.real {ω | F t T ω = U ∧ F s t ω = V ∧ F 0 s ω = W} =
      wordMass μ (T-t) U * wordMass μ (t-s) V * wordMass μ s W := by
  intro K X F
  obtain ⟨_,hx,hi⟩ := letters_law L h
  let D := countTriple W.length V.length U.length
  let Y := U ++ V ++ W
  have he : {ω | F t T ω = U ∧ F s t ω = V ∧ F 0 s ω = W} =ᵐ[P]
      ((incrementTriple s t T ∘ K) ⁻¹' {D} ∩ (back Y.length ∘ X) ⁻¹' {Y.get}) := by
    filter_upwards [regular_ae h.1] with ω hn
    have hz : K ω 0 = 0 := Finset.sum_eq_zero fun i _ => (hn i.val).1
    exact window_fiber (K ω) (X ω) (Ring.total_mono L hn) hz hst htT U V W
  have hind : IndepFun (incrementTriple s t T ∘ K) (back Y.length ∘ X) P :=
    hi.comp (triple_meas s t T) (back_meas Y.length)
  rw [measureReal_congr he, independent_test hind (measurableSet_singleton _)
    (measurableSet_singleton _)]
  have hm := three_counts L h.1 hst htT W.length V.length U.length
  rw [show P.real ((incrementTriple s t T ∘ K) ⁻¹' {D}) = _ from hm,word_atom hx]
  unfold Y
  rw [labelWeight.append,labelWeight.append,← word_mass_factor,← word_mass_factor,
    ← word_mass_factor]
  ring

theorem windowRecords : WindowRecords.{u} := by
  intro d L _ s t T hst htT
  constructor
  · intro n hn b
    exact ⟨split_word hn b d L hst htT,window_histogram hn b d hst⟩
  intro μ _ Ω _ P _ N B h
  let _ : MeasurableSpace (List (Ring.Letter L)) := ⊤
  obtain ⟨hk,hx,_⟩ := letters_law L (shifted_inputs h d)
  exact takeWindow_meas hk hx.1 s t

end TetrominoDeposition.LineVariance.SelectedSpacing
