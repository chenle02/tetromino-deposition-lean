/-
Le Chen. P:sh-chord A2, Chapter 20, first tracking phase. Stopped and resumed records. Adapted
from Cell/DeliveryFailure, StoppedChoice, BackwardDelivery and IncomingChoice.
-/
module

public import TetrominoDeposition.Sh.TrackTarget
public import TetrominoDeposition.Cell.FreshTrackingClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Track

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m : ℝ}

/-- Moving the linear term to the two endpoints preserves the integer
route weight and reduces the centred condition to ordinary delivery. -/
def priced (m : ℝ) (V : ℤ → ℝ) (z : ℤ) := V z + m*z

lemma price_iff (n : Counts) (b : Marks) (m : ℝ) (t l : Time) (y : ℤ)
    (A : ℤ → Prop) (V : ℤ → ℝ) (c : ℝ) :
    tiltDelivers n b m t l y A V c ↔ delivers n b t l y A (priced m V) (c + m*y) := by
  constructor <;> rintro ⟨z,hz,k,hk,he⟩ <;> refine ⟨z,hz,k,hk,?_⟩ <;>
    simp only [priced] at he ⊢ <;> linarith only [he]

def failed (N : Ω → Counts) (M : Ω → Marks) (t l : Time) (A : ℤ → Prop)
    (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :=
  {ω | ¬ delivers (N ω) (M ω) t l y A V c}

lemma past (hc : Inputs μ P N M) (ht : t ≤ l)
    (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    (atCut l ∘ recordOf N M) ⁻¹' (rejected ⟨(t,l),ht⟩ A V y c) =ᵐ[P]
      failed N M t l A V y c := by
  filter_upwards [search_event hc.1] with ω h
  exact rejected_iff h.1 (M ω) ht A V y c

lemma meas (hc : Inputs μ P N M) (ht : t ≤ l)
    (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    NullMeasurableSet (failed N M t l A V y c) P :=
  (((atCut_meas l).comp (record_meas hc)) (rejected_meas ⟨(t,l),ht⟩ A V y c)
    ).nullMeasurableSet.congr (past hc ht A V y c)

lemma choose_past (hc : Inputs μ P N M) (ht : t ≤ l)
    {G : ℤ → Prop} {A : ℤ → Prop} {V U : ℤ → ℝ} {J : Ω → ℤ}
    (hi : IndepFun J (atCut l ∘ recordOf N M) P) (hm : Measurable J)
    (hd : 0 ≤ D)
    (hu : ∀ z, G z → P.real (failed N M t l A V z (U z)) ≤ D) :
    P.real {ω | G (J ω) ∧ ω ∈ failed N M t l A V (J ω) (U (J ω))} ≤ D := by
  classical
  let B := fun z => if G z then rejected ⟨(t,l),ht⟩ A V z (U z) else ∅
  have hb (z : ℤ) : MeasurableSet (B z) := by
    unfold B
    split
    · exact rejected_meas _ _ _ _ _
    · exact MeasurableSet.empty
  have hu' (z : ℤ) :
      P.real ((atCut l ∘ recordOf N M) ⁻¹' B z) ≤ D := by
    unfold B
    split
    · next hg =>
      rw [measureReal_congr (past hc ht A V z (U z))]
      exact hu z hg
    · simpa using hd
  refine le_trans (le_of_eq (measureReal_congr ?_)) (countable_choice_bound hi hm B hb hd hu')
  filter_upwards [search_event hc.1] with ω hn
  by_cases h : G (J ω)
  · simp only [mem_ofPred_eq,h,true_and,B,ite_eq_left h,comp_apply,recordOf,failed]
    exact (rejected_iff hn.1 _ ht A V _ _).symm
  simp [h,B]

lemma extend (hc : Inputs μ P N M) (ht : t ≤ u) (hu : u ≤ l)
    {G : ℤ → Prop} {A : ℤ → Prop} {V U : ℤ → ℝ} {J : Ω → ℤ}
    (hi : IndepFun J (atCut u ∘ recordOf N M) P) (hm : Measurable J)
    (hd : 0 ≤ D)
    (hf : ∀ z, G z → P.real (failed N M t u A V z (U z)) ≤ D)
    {B : Set Ω} {r : ℝ} (hb : P.real B ≤ r)
    (hs : ∀ᵐ ω ∂P, ω ∉ B → G (J ω) ∧
      ∃ k ∈ weightsAt (N ω) (M ω) u l (J ω) y, c ≤ (k:ℝ)+U (J ω)) :
    P.real (failed N M t l A V y c) ≤ r+D := by
  have hp := choose_past hc ht hi hm hd hf
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add hb hp))
  filter_upwards [hs] with ω h h₁
  by_cases hB : ω ∈ B
  · exact .inl hB
  obtain ⟨hg,k,hk,hk'⟩ := h hB
  exact .inr ⟨hg,fun h₂ => h₁ (deliver_join ht hu hk hk' h₂)⟩

def winner (N : Ω → Counts) (M : Ω → Marks) (u d : Time) (y : ℤ) (p : ℝ) (ω : Ω) :=
  y+(observe .output p d y (readScores (resumeAt u (N ω,M ω)))).2

lemma independent (hc : Inputs μ P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IndepFun (winner N M u d y p) (atCut u ∘ recordOf N M) P ∧
    Measurable (winner N M u d y p) := by
  let f : Catalogue → ℤ := fun r => y+(observe .output p d y (readScores r)).2
  have hm : Measurable f := measurable_const.add ((observe_meas .output p d y).snd.comp scores_meas)
  exact ⟨(cut_inputs hc u).1.symm.comp hm measurable_id,
    hm.comp ((resume_meas u).comp (record_meas hc))⟩

lemma later_law [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (u d : Time) (y : ℤ) (p : ℝ) :
    IdentDistrib (fun ω => laterValue (N ω) (M ω) u d y p)
      (scoreFromZero N M .output p y d) P P :=
  (field_split hc u).2.comp (observe_meas .output p d y).fst

end TetrominoDeposition.Sh.Link.Track
