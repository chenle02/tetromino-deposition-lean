/-
Le Chen. T:line-variance, L:jar-spacing. Exact insertion masses for Chapter 13. Adapted from
Cell/SpacingMassClosure and its inputs SplitWeight, FilteredLists, OneColumnMass, UnseenLabels and
PairFactor. Use all marks and prescribe just the second mark for a wait.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.Windows
public import TetrominoDeposition.Cell.OneColumnMass

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

open Cell.Competition (merges split_merged merged_split count_merges atom_sum)

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U V W A D Y : List (Ring.Letter L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}
  {F : Ω → List (Ring.Letter L)} {f : Ring.Letter L → Bool}

lemma windows (d : ℤ) (L : ℕ) [NeZero L] (hst : s ≤ t) (htT : t ≤ T)
    (g : Inputs μ P N B) :
    let R := fun a b ω => windowWord d L (N ω) (B ω) a b
    let _ : MeasurableSpace (List (Ring.Letter L)) := ⊤
    Measurable (R t T) ∧ Measurable (R s t) ∧ Measurable (R 0 s) ∧
    ∀ U V W, P.real {ω | R t T ω = U ∧ R s t ω = V ∧ R 0 s ω = W} =
      wordMass μ (T-t) U * wordMass μ (t-s) V * wordMass μ s W := by
  intro R inst
  have hg := shifted_inputs g d
  obtain ⟨hk,hx,_⟩ := letters_law L hg
  exact ⟨takeWindow_meas hk hx.1 t T,takeWindow_meas hk hx.1 s t,
    takeWindow_meas hk hx.1 0 s,block_law L hg hst htT⟩

def withinPart (p : ZMod L → Bool) (V : List (Ring.Letter L)) := V.filter fun z => p z.1

def outsidePart (p : ZMod L → Bool) (V : List (Ring.Letter L)) := V.filter fun z => !(p z.1)

def eraseSite (i : ZMod L) (V : List (Ring.Letter L)) := V.filter fun z => z.1 != i

def marksProduct (μ : Measure Mark) (U : List (Ring.Letter L)) :=
  (U.map fun z => μ.real {z.2}).prod

def listFactor (μ : Measure Mark) (h : Time) (U : List (Ring.Letter L)) : ℝ :=
  (h:ℝ)^U.length / U.length.factorial * marksProduct μ U

omit [NeZero L] in
lemma word_factor (μ : Measure Mark) (h : Time) (U : List (Ring.Letter L)) :
    wordMass μ h U = Real.exp (-((L:ℝ)*h)) * listFactor μ h U := by
  unfold wordMass listFactor marksProduct
  ring

omit [NeZero L] in
lemma split_product (p : Ring.Letter L → Bool) (U : List (Ring.Letter L)) (μ : Measure Mark) :
    marksProduct μ U =
      marksProduct μ (U.filter p) * marksProduct μ (U.filter fun z => !(p z)) := by
  induction U with
  | nil => simp [marksProduct]
  | cons z U ih =>
    have ht (V : List (Ring.Letter L)) :
        marksProduct μ (z::V) = μ.real {z.2} * marksProduct μ V := by simp [marksProduct]
    rw [ht,ih]
    cases hp : p z <;> simp [hp,ht,mul_assoc,mul_left_comm]

omit [NeZero L] in
lemma split_factor (p : Ring.Letter L → Bool)
    (ha : U.filter p = A) (hb : U.filter (fun z => !(p z)) = D) (μ : Measure Mark) (h : Time) :
    (((A.length+D.length).choose D.length:ℕ):ℝ) * listFactor μ h U =
      listFactor μ h A * listFactor μ h D := by
  have hl := List.length_eq_length_filter_add (l:=U) p
  rw [ha,hb] at hl
  have hc : (((A.length+D.length).choose D.length:ℕ):ℝ) * A.length.factorial *
      D.length.factorial = ((A.length+D.length).factorial:ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial A.length D.length
  unfold listFactor
  rw [hl,split_product p U,ha,hb,pow_add]
  field_simp
  rw [← hc]
  ring

omit [NeZero L] [IsProbabilityMeasure μ] in
lemma filtered_lists (hc : MeasurableSet C)
    (hm : ∀ w, MeasurableSet {ω | F ω = w})
    (ha : ∀ z ∈ A, f z = true) (hd : ∀ z ∈ D, f z = false)
    (mass : ∀ U, U.filter f = A → U.filter (fun z => !(f z)) = D →
      P.real {ω | ω ∈ C ∧ F ω = U} = c * listFactor μ h U) :
    P.real {ω | ω ∈ C ∧ (F ω).filter f = A ∧ (F ω).filter (fun z => !(f z)) = D} =
      c * listFactor μ h A * listFactor μ h D := by
  classical
  let E := fun U => {ω | ω ∈ C ∧ F ω = U}
  have eq : {ω | ω ∈ C ∧ (F ω).filter f = A ∧ (F ω).filter (fun z => !(f z)) = D} =
      ⋃ U ∈ merges A D, E U := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hw,he,hg⟩
      exact ⟨F ω,by rw [← he,← hg]; exact split_merged _ _,hw,rfl⟩
    · rintro ⟨U,hU,hw,hf⟩
      rw [← hf] at hU
      exact ⟨hw,merged_split ha hd hU⟩
  have hh : (merges A D : Set (List (Ring.Letter L))).PairwiseDisjoint E := by
    intro U _ V _ hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.symm.trans hv.2)
  have hn : ((merges A D).card:ℝ) ≠ 0 := by
    rw [count_merges ha hd]
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [eq,measureReal_biUnion_finset hh (fun w _ => hc.inter (hm w))]
  have hs : ∀ w ∈ merges A D, P.real (E w) =
      c * listFactor μ h A * listFactor μ h D / (merges A D).card := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := merged_split ha hd hw
    rw [eq_div_iff hn,count_merges ha hd]
    unfold E
    rw [mass w h₁ h₂,mul_assoc,mul_comm (listFactor μ h w),split_factor f h₁ h₂,mul_assoc]
  rw [Finset.sum_congr rfl hs,Finset.sum_const,nsmul_eq_mul]
  field_simp

lemma one_column_mass (g : Inputs μ P N B) (h : Time) :
    ∑' w : List (Ring.Letter 1), wordMass μ h w = 1 := by
  let F := fun ω => windowWord 0 1 (N ω) (B ω) 0 h
  let : MeasurableSpace (List (Ring.Letter 1)) := ⊤
  let : MeasurableSingletonClass (List (Ring.Letter 1)) := ⟨fun _ => trivial⟩
  obtain ⟨_,hm,_,hl⟩ := windows 0 1 (s:=0) (T:=h) (t:=h) bot_le le_rfl g
  have hF : Measurable F := hm
  have ht := atom_sum (P:=P) (f:=F) MeasurableSet.univ
    (fun w => hF (measurableSet_singleton w))
  rw [probReal_univ] at ht
  refine (tsum_congr fun w => ?_).trans ht.symm
  have hb (n : Counts) (b : Marks) (s : Time) : windowWord 0 1 n b s s = [] := by simp [windowWord]
  have he : wordMass μ 0 ([] : List (Ring.Letter 1)) = 1 := by simp [wordMass]
  simpa only [F,hb,true_and,and_true,mem_univ,tsub_zero,tsub_self,he,one_mul,mul_one]
    using (hl [] w []).symm

/-- Read just the marks in the reserved column. -/
def reserved (i : ZMod L) (W : List (Ring.Letter L)) : List (Ring.Letter 1) :=
  (W.filter fun z => z.1 == i).map fun z => (0,z.2)

def atSite (i : ZMod L) (w : List (Ring.Letter 1)) : List (Ring.Letter L) := w.map fun z => (i,z.2)

omit [NeZero L] in
lemma reserved_iff (i : ZMod L) (W : List (Ring.Letter L)) (w : List (Ring.Letter 1)) :
    reserved i W = w ↔ W.filter (fun z => z.1 == i) = atSite i w := by
  have hr : atSite i (reserved i W) = W.filter fun z => z.1 == i := by
    unfold atSite reserved
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro z hz
    exact Prod.ext ((beq_iff_eq.mp (List.mem_filter.mp hz).2).symm) rfl
  constructor
  · intro he
    rw [← he,hr]
  · intro he
    unfold reserved
    rw [he,atSite,List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro z _
    exact Prod.ext (Subsingleton.elim _ _) rfl

omit [NeZero L] in
lemma factor_reserved (i : ZMod L) (w : List (Ring.Letter 1)) (μ : Measure Mark) (h : Time) :
    Real.exp (-(h:ℝ)) * listFactor μ h (atSite i w) = wordMass μ h w := by
  rw [word_factor]
  simp [listFactor,marksProduct,atSite,comp_def]

omit [NeZero L] [IsProbabilityMeasure μ] in
/-- Exact mass with the reserved labels and the ordinary labels specified. -/
lemma separate_reserved (hc : MeasurableSet C) (hm : ∀ w, MeasurableSet {ω | F ω = w})
    (hp : p i = true) (ha : ∀ z ∈ A, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor μ h w) (w : List (Ring.Letter 1)) :
    P.real {ω | (ω ∈ C ∧ eraseSite i (F ω) = A) ∧ reserved i (F ω) = w} =
      c * listFactor μ h A * listFactor μ h (atSite i w) := by
  let f := fun z : Ring.Letter L => z.1 != i
  have hu : ∀ z ∈ atSite i w, z.1 = i := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have e : (fun z => !(f z)) = (fun z : Ring.Letter L => z.1 == i) := by
    funext z
    exact Bool.not_not (z.1 == i)
  have he := filtered_lists (P:=P) (c:=c) (μ:=μ) (h:=h) (A:=A) (D:=atSite i w)
    (f:=f) hc hm (fun z hz => by simp [f,(ha z hz).2]) (fun z hz => by simp [f,hu z hz])
  have hg : ∀ U, U.filter f = A → U.filter (fun z => !(f z)) = atSite i w →
      P.real {ω | ω ∈ C ∧ F ω = U} = c * listFactor μ h U := by
    intro U hA _h
    apply hl
    intro z hz
    by_cases hi : z.1 = i
    · exact hi ▸ hp
    · have ht : z ∈ U.filter f := List.mem_filter.mpr ⟨hz,by simp [f,hi]⟩
      exact (ha z (hA ▸ ht)).1
  have hs := he hg
  rw [e] at hs
  simpa only [and_assoc,reserved_iff,eraseSite,f] using hs

lemma forget_reserved [MeasurableSpace (List (Ring.Letter L))] [MeasurableSingletonClass (List (Ring.Letter L))]
    (g : Inputs μ P N B) (hc : MeasurableSet C) (hm : Measurable F)
    (hp : p i = true) (ha : ∀ z ∈ A, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor μ h w) :
    Real.exp (-(h:ℝ)) * P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A} =
      c * listFactor μ h A := by
  let E := {ω | ω ∈ C ∧ eraseSite i (F ω) = A}
  have he : MeasurableSet E :=
    hc.inter (hm (Set.to_countable {w | eraseSite i w = A}).measurableSet)
  have hY : ∀ w, MeasurableSet {ω | reserved i (F ω) = w} :=
    fun w => hm (Set.to_countable {V | reserved i V = w}).measurableSet
  have ht := atom_sum (P:=P) (f:=reserved i ∘ F) he hY
  rw [show P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A} = _ from ht,← tsum_mul_left]
  calc
    _ = ∑' w : List (Ring.Letter 1), c * listFactor μ h A * wordMass μ h w := by
      apply tsum_congr
      intro w
      dsimp only [E,comp_apply,Set.mem_ofPred_eq]
      rw [separate_reserved hc (fun w => hm (measurableSet_singleton w)) hp ha hl,
        ← factor_reserved i]
      ring
    _ = _ := by rw [tsum_mul_left,one_column_mass g,mul_one]

omit [NeZero L] in
lemma marks_append (μ : Measure Mark) (A D : List (Ring.Letter L)) :
    marksProduct μ (A ++ D) = marksProduct μ A * marksProduct μ D := by
  simp [marksProduct]

omit [NeZero L] in
lemma marks_cons (μ : Measure Mark) (z : Ring.Letter L) (Y : List (Ring.Letter L)) :
    marksProduct μ (z::Y) = μ.real {z.2} * marksProduct μ Y := by
  simp [marksProduct]

omit [NeZero L] [IsProbabilityMeasure μ] in
/-- One prescribed mark costs one factor of its mass. -/
lemma insert_one (A D : List (Ring.Letter L)) (i : ZMod L) (g : Mark) :
    listFactor μ h (A ++ (i,g)::D) =
      ((h:ℝ) * μ.real {g} / (((A.length+D.length:ℕ):ℝ)+1)) *
        listFactor μ h (A ++ D) := by
  simp only [listFactor,marks_append,marks_cons,List.length_append,List.length_cons,
    ← Nat.add_assoc,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

omit [NeZero L] [IsProbabilityMeasure μ] in
lemma insert_two (A D : List (Ring.Letter L)) (i : ZMod L) (g e : Mark) :
    listFactor μ h (A ++ (i,e)::(i,g)::D) =
      μ.real {e} * ((h:ℝ)^2 * μ.real {g} /
        ((((A.length+D.length:ℕ):ℝ)+1)*(((A.length+D.length:ℕ):ℝ)+2))) *
        listFactor μ h (A ++ D) := by
  rw [insert_one, insert_one]
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
  rw [show (A.length:ℝ) + ((D.length:ℝ)+1) + 1 = A.length + (D.length:ℝ) + 2 by ring]
  rw [← div_div]
  ring

lemma mark_total (μ : Measure Mark) [IsProbabilityMeasure μ] : ∑ e : Mark, μ.real {e} = 1 := by
  have hd : Pairwise (Disjoint on (fun e : Mark => ({e} : Set Mark))) :=
    fun _ _ he => Set.disjoint_singleton.mpr he
  rw [← measureReal_iUnion_fintype hd (fun _ => measurableSet_singleton _)]
  have he : (⋃ e : Mark, ({e} : Set Mark)) = univ := eq_univ_of_forall fun e =>
    mem_iUnion.mpr ⟨e,rfl⟩
  rw [he,probReal_univ]

/-- Exact insertion with outside data U,W and complementary middle
subword V fixed. The record leaves the times and the interleaving with
V free, including when the first or last gap is chosen. -/
lemma gap_events [MeasurableSpace (List (Ring.Letter L))]
    [MeasurableSingletonClass (List (Ring.Letter L))]
    (g : Inputs μ P N B) (hc : MeasurableSet C) (hm : Measurable F)
    (hp : p i = true) (ha : ∀ z ∈ A ++ D, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor μ h w) (b : Mark) :
    let d := P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A ++ D}
    let m := A.length + D.length
    P.real {ω | ω ∈ C ∧ F ω = A ++ (i,b)::D} = oneFactor μ h m b * d ∧
    P.real {ω | ω ∈ C ∧ ∃ e : Mark, F ω = A ++ (i,e)::(i,b)::D} = twoFactor μ h m b * d := by
  intro d m
  have hmass : Real.exp (-(h:ℝ)) * d = c * listFactor μ h (A ++ D) :=
    forget_reserved g hc hm hp ha hl
  have hA : ∀ z ∈ A, p z.1 = true := fun z hz => (ha z (List.mem_append_left _ hz)).1
  have hD : ∀ z ∈ D, p z.1 = true := fun z hz => (ha z (List.mem_append_right _ hz)).1
  constructor
  · rw [hl _ (by simp only [List.forall_mem_append,List.forall_mem_cons]; exact ⟨hA,hp,hD⟩),
      insert_one, mul_left_comm, ← hmass, oneFactor]
    unfold m
    ring
  let E := fun e : Mark => {ω | ω ∈ C ∧ F ω = A ++ (i,e)::(i,b)::D}
  have hE : {ω | ω ∈ C ∧ ∃ e : Mark, F ω = A ++ (i,e)::(i,b)::D} = ⋃ e, E e := by
    ext ω
    simp only [E,mem_iUnion,Set.mem_ofPred_eq,← exists_and_left]
  have hd : Pairwise (Disjoint on E) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro ω hx hy
    have hxy' := List.append_cancel_left (hx.2.symm.trans hy.2)
    simp [hxy] at hxy'
  have he (e : Mark) : P.real (E e) = μ.real {e} * (twoFactor μ h m b * d) := by
    unfold E
    rw [hl _ (by simp only [List.forall_mem_append,List.forall_mem_cons]; exact ⟨hA,hp,hp,hD⟩),
      insert_two, mul_left_comm, ← hmass, twoFactor]
    unfold m
    ring
  rw [hE,measureReal_iUnion_fintype hd (fun _ => hc.inter (hm (measurableSet_singleton _))),
    Finset.sum_congr rfl (fun e _ => he e),← Finset.sum_mul,mark_total,one_mul]

omit [NeZero L] [IsProbabilityMeasure μ] in
lemma inner_law (μ : Measure Mark) (h : Time) (c : ℝ) (p : ZMod L → Bool)
    (hc : MeasurableSet C)
    (hm : ∀ w, MeasurableSet {ω | F ω = w}) (hv : ∀ z ∈ V, p z.1 = false)
    (hF : ∀ Z, P.real {ω | ω ∈ C ∧ F ω = Z} = c * wordMass μ h Z) :
    ∀ Y, (∀ z ∈ Y, p z.1 = true) →
      P.real {ω | (ω ∈ C ∧ outsidePart p (F ω) = V) ∧ withinPart p (F ω) = Y} =
        c * Real.exp (-((L:ℝ)*h)) * listFactor μ h V * listFactor μ h Y := by
  intro Y hy
  have he := filtered_lists (P:=P) (A:=Y) (D:=V) (μ:=μ) (h:=h)
    (c:=c * Real.exp (-((L:ℝ)*h))) (f:=fun z => p z.1) hc hm hy hv
    (fun Z _ _ => by rw [hF,word_factor,mul_assoc])
  rw [mul_right_comm _ (listFactor μ h V),← he]
  congr 1
  ext ω
  exact and_assoc.trans (and_congr Iff.rfl and_comm)

theorem extraMass : ExtraMass.{u} := by
  intro d L _ s t T hst htT μ _ Ω _ P _ N B g p i hp U W A D V b ha hv R keep X
  let : MeasurableSpace (List (Ring.Letter L)) := ⊤
  let : MeasurableSingletonClass (List (Ring.Letter L)) := ⟨fun _ => trivial⟩
  obtain ⟨mu,mv,mw,hl⟩ := windows d L hst htT g
  let C := {ω | R t T ω = U ∧ R 0 s ω = W}
  have hc : MeasurableSet C := (mu (measurableSet_singleton U)).inter
    (mw (measurableSet_singleton W))
  have hx : Measurable X := (measurable_of_countable (withinPart p)).comp mv
  have hk : MeasurableSet {ω | ω ∈ C ∧ outsidePart p (R s t ω) = V} :=
    hc.inter (mv (Set.to_countable {Z | outsidePart p Z = V}).measurableSet)
  let c := wordMass μ (T-t) U * wordMass μ s W
  have hf : ∀ Z, P.real {ω | ω ∈ C ∧ R s t ω = Z} = c * wordMass μ (t-s) Z := by
    intro Z
    have he : {ω | ω ∈ C ∧ R s t ω = Z} =
        {ω | R t T ω = U ∧ R s t ω = Z ∧ R 0 s ω = W} := by
      ext ω
      exact and_assoc.trans (and_congr Iff.rfl and_comm)
    rw [he,hl]
    unfold c
    ring
  have hi := inner_law μ (t-s) c p hc (F:=R s t)
    (fun Z => mv (measurableSet_singleton Z)) hv hf
  have ht := gap_events g hk hx hp ha hi b
  simpa only [keep,X,C,Set.mem_ofPred_eq,and_assoc,withinPart,outsidePart,eraseSite] using ht

end TetrominoDeposition.LineVariance.SelectedSpacing
