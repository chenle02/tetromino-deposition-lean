/- Le Chen. X1b. A unit of mass for the unique merging launch, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Insertion

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity Cell
open scoped ENNReal
namespace Count
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources}

open CuttingPlanarity

def flag (T : Time) (A B : Sources) (i : ℤ) : Counts × Time → ℝ≥0∞ :=
  ((Observe.merge_reader T A B i).choose).indicator (fun _ => 1)

lemma flag_meas (T : Time) (A B : Sources) (i : ℤ) : Measurable (flag T A B i) :=
  measurable_const.indicator (Observe.merge_reader T A B i).choose_spec.1

variable {n : Counts} {p q : History} {i j : ℤ} {t : Time}

lemma flag_read (hn : good n) (h : rightPair n T A B p q) (ht : t ≤ T) :
    flag T A B i (n,t) = if mergeAt p q t i then 1 else 0 := by
  have eq : (n,t) ∈ (Observe.merge_reader T A B i).choose ↔ mergeAt p q t i := by
    rw [(Observe.merge_reader T A B i).choose_spec.2 n hn t ht]
    constructor
    · rintro ⟨a,b,h',hm⟩
      have hu : pre t ∈ Icc (pre T) (post 0) :=
        ⟨(span_pre ht).2.2.1,(pre_le_post _).trans (post_zero _)⟩
      have hv : post t ∈ Icc (pre T) (post 0) :=
        ⟨hu.1.trans (pre_le_post _),post_zero _⟩
      unfold mergeAt
      rw [right_site (c := pre t) h.1 h'.1 (pre_layer _ _) hu,right_site (c := pre t) h.2 h'.2 (pre_layer _ _) hu,
          right_site (c := post t) h.1 h'.1 (post_layer _ _) hv,right_site (c := post t) h.2 h'.2 (post_layer _ _) hv]
      exact hm
    exact fun hm => ⟨p,q,h,hm⟩
  simp only [flag,indicator,eq]

def hits (T : Time) (A B : Sources) (i j : ℤ) (n : Counts) : ℝ≥0∞ :=
  ∑' v : {v : Time // v ≤ T ∧ ring n j v}, flag T A B i (n,v)

lemma hits_zero (hn : good n) (h : rightPair n T A B p q)
    (he : ∀ u ≤ T, ring n j u → ¬mergeAt p q u i) : hits T A B i j n = 0 := by
  unfold hits
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro v
  rw [flag_read hn h v.2.1,ite_eq_right (he v v.2.1 v.2.2)]

lemma hits_one (hn : good n) (h : rightPair n T A B p q)
    (ht : t ≤ T) (hr : ring n j t) (hm : mergeAt p q t i) :
    hits T A B i j n = 1 := by
  unfold hits
  rw [tsum_eq_single (⟨t,ht,hr⟩ : {v : Time // v ≤ T ∧ ring n j v})]
  · exact (flag_read hn h ht).trans (ite_eq_left hm)
  intro v hv
  rw [flag_read hn h v.2.1,ite_eq_right]
  intro hm'
  exact hv (Subtype.ext (le_antisymm (merger_order hn h v.2.1 hm' hm)
    (merger_order hn h ht hm hm')))

def total (T : Time) (A B : Sources) (n : Counts) :=
  ∑' i : ℤ, (hits T A B i i n + hits T A B i (i+1) n)

lemma total_eq (hn : good n) (ht : 0 < T) (hs : Separated A B) :
    total T A B n = if meets n T A B then 1 else 0 := by
  obtain ⟨p,hp⟩ := extreme_exists hn (whole T) true A
  obtain ⟨q,hq⟩ := extreme_exists hn (whole T) true B
  have h : rightPair n T A B p q := ⟨hp,hq⟩
  unfold total
  split
  next he =>
    obtain ⟨⟨t,i,j⟩,⟨ht',hr,hj,hm⟩,hu⟩ := (firstMerger n hn T ht A B hs p q h).mp he
    have hz (x y : ℤ) (hy : y = x ∨ y = x+1) (hne : (x,y) ≠ (i,j)) :
        hits T A B x y n = 0 := by
      refine hits_zero hn h fun u hle hr' hx => ?_
      exact hne (congrArg Prod.snd (hu (u,x,y) ⟨⟨hr'.1,hle⟩,hr',hy,hx⟩))
    have hone : hits T A B i j n = 1 := hits_one hn h ht'.2 hr hm
    change j = i ∨ j = i+1 at hj
    rw [tsum_eq_single i]
    · rcases hj with rfl|rfl
      · rw [hone,hz _ _ (.inr rfl) (by simp),add_zero]
      rw [hone,hz _ _ (.inl rfl) (by simp),zero_add]
    intro x hx
    rw [hz x x (.inl rfl) (by simp [hx]),hz x (x+1) (.inr rfl) (by simp [hx]),zero_add]
  next he =>
    have hz (x y : ℤ) : hits T A B x y n = 0 := hits_zero hn h fun u hle _ hx =>
      he ((meet_given h).mpr ⟨_,meet_post h hle hx⟩)
    simp only [hz,zero_add,tsum_zero]

end Count

end TetrominoDeposition.Sh.Vacancy
