/-
Le Chen. I4a, following SQ1 Q4. Test and event translations at the real-time interface.
Adapted from Sh/Scales/TestInterface.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestSign
public import TetrominoDeposition.Sh.UprightScales.TestChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

namespace Path.Diagram

variable (X : Diagram Ω) {r : Time} {l H η c C : ℝ}

lemma rise_two (h : Inputs.{u}) (t b : ℝ) : MemLp (X.rise 0 t b) 2 X.law := by
  let Y (y : ℤ) := fun ω => max (X.score 0 t 0 y ω - t * X.speed 0) 0
  have hy (y : ℤ) : MemLp (Y y) 2 X.law := by
    obtain ⟨_,_,m⟩ := h.1.2.2.2.1.1 2 (span (X.slab 0 t))
    have hf : MemLp (X.score 0 t 0 y) 2 X.law := by
      unfold score
      simpa using ((m (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks (X.slab 0 t) le_rfl).1 y .output 0).1
    exact (hf.sub (memLp_const _)).pos_part
  have hfin : {y : ℤ | |(y:ℝ)| ≤ b}.Finite := by
    refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
    intro y hy'
    have e := abs_le.mp ((show |(y:ℝ)| ≤ b from hy').trans (Int.le_ceil b))
    exact ⟨by exact_mod_cast e.1,by exact_mod_cast e.2⟩
  have aux (S : Set ℤ) (hs : S.Finite) :
      MemLp (fun ω => sSup ((fun y => Y y ω) '' S)) 2 X.law := by
    induction S, hs using Set.Finite.induction_on with
    | empty => simpa only [image_empty] using (memLp_const (sSup (∅ : Set ℝ)) (μ := X.law) (p := 2))
    | @insert y S _ hf ih =>
      rcases S.eq_empty_or_nonempty with rfl|hne
      · simpa only [insert_empty_eq,image_singleton,csSup_singleton] using hy y
      have e (ω : Ω) : sSup ((fun i => Y i ω) '' insert y S) =
          max (Y y ω) (sSup ((fun i => Y i ω) '' S)) := by
        rw [image_insert_eq,csSup_insert (hf.image _).bddAbove (hne.image _)]
      simp only [e]
      exact (hy y).sup ih
  exact aux _ hfin

lemma tests_in (h : Inputs.{u}) (ht : Tests.{u} (X.speed 0) η r H l) :
    X.TestAt η 0 r l H := by
  obtain ⟨h₁,h₂,h₃⟩ := ht Ω X.law X.N X.clocks
  refine ⟨?_,(X.rise_two h _ _).integrable_sq,?_,?_⟩
  · intro p hp
    have he := h₁ p.toNNReal (by simpa using Real.toNNReal_mono hp.2)
    rw [X.score_zero,physical]
    rwa [Real.coe_toNNReal _ hp.1] at he
  · have he : X.rise 0 r (H/l) = fun ω => UprightScales.rise (X.N ω) r (H/l) (X.speed 0) := by
      funext ω
      simp only [rise,X.score_zero,physical,Real.toNNReal_coe,UprightScales.rise,Upright.field]
    rw [he]
    exact (Real.sqrt_le_iff.mp h₂).2
  · rw [zero_add,zero_sub,X.score_zero,X.score_zero,physical,Real.toNNReal_coe]
    refine (measureReal_mono ?_).trans h₃
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    linarith only [hω]

private lemma interval_hull {J : Set ℤ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ b) :
    ∃ i j : ℤ, i ≤ j ∧ (j : ℝ) - i ≤ b ∧ J ⊆ Icc i j := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,0,le_rfl,by simpa using hb,empty_subset _⟩
  obtain ⟨y,hy⟩ := hne
  have hf : J.Finite := by
    refine (finite_Icc (y-⌈b⌉) (y+⌈b⌉)).subset ?_
    intro x hx
    have hh := abs_le.mp ((hd x hx y hy).trans (Int.le_ceil b))
    have ha : -(⌈b⌉:ℤ) ≤ x-y := by exact_mod_cast hh.1
    have he : x-y ≤ (⌈b⌉:ℤ) := by exact_mod_cast hh.2
    exact ⟨by omega,by omega⟩
  let F := hf.toFinset
  have hF : F.Nonempty := ⟨y,hf.mem_toFinset.mpr hy⟩
  have hi := F.min'_mem hF
  have hj := F.max'_mem hF
  exact ⟨_,_,F.min'_le _ hj,(le_abs_self _).trans
    (hd _ (hf.mem_toFinset.mp hj) _ (hf.mem_toFinset.mp hi)),fun x hx =>
      ⟨F.min'_le _ (hf.mem_toFinset.mpr hx),F.le_max' _ (hf.mem_toFinset.mpr hx)⟩⟩

lemma tails_out (h : Inputs.{u}) (hH : 0 < H) (hl : 0 < l)
    (ht : X.Tails c C 0 r l H 0) (z : ℝ) (hz : 1 ≤ z) :
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ H / l) →
      X.law.real {ω | Upright.Scale.Excess (X.N ω) r J (X.speed 0) H l z} ≤ C * Real.exp (-(c * z))) ∧
    ∀ p : Time, p ≤ r →
      X.law.real {ω | z * H < (p : ℝ) * X.speed 0 - Upright.field X.N p 0 0 ω} ≤
        C * Real.exp (-(c * z)) := by
  obtain ⟨hu,hd⟩ := ht r le_rfl z hz
  rw [neg_mul] at hu hd
  constructor
  · intro J hJ
    obtain ⟨i,j,hij,hb,hsub⟩ := interval_hull (div_pos hH hl).le hJ
    refine (measureReal_mono ?_).trans (hu i j hij hb)
    rintro ω ⟨p,hp,y,hy,x,q,hq,hq'⟩
    have hp' : (p:ℝ) ≤ r := by exact_mod_cast hp
    refine ⟨p,⟨(show 0 ≤ (p:ℝ) by positivity),hp'⟩,y,hsub hy,x,q,⟨q,?_,by ring⟩,by simpa only [zero_mul,sub_zero] using hq'⟩
    rw [slabWeight,slab_start,X.slab_finish (p := (p:ℝ)) (sub_nonneg.mpr hp') (show 0 ≤ (p:ℝ) by positivity),
      sub_add_cancel,physical,physical,← NNReal.coe_sub hp,Real.toNNReal_coe,Real.toNNReal_coe]
    exact hq
  intro p hp
  have hp' : (p:ℝ) ≤ r := by exact_mod_cast hp
  have he := X.score_law h ((r:ℝ)-p) p 0 0
  rw [X.score_zero,physical,Real.toNNReal_coe] at he
  have hm : MeasurableSet {x : ℝ | z*H < (p:ℝ) * X.speed 0 - x} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  exact (congrArg ENNReal.toReal (he.measure_mem_eq hm)).symm.le.trans
    (hd p ⟨(show 0 ≤ (p:ℝ) by positivity),hp'⟩)

end Path.Diagram

end TetrominoDeposition.Sh.UprightScales
