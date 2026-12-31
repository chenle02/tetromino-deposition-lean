/-
Le Chen. P:sh-chord A2, Chapter 20. General marks. Adapted from Cell/DeliveryFailure,
LinkFailure, StoppedChoice and BackwardDelivery.
-/
module

public import TetrominoDeposition.Sh.RunTarget
public import TetrominoDeposition.Sh.Run.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C K L : ℝ}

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

omit [MeasurableSpace Ω] in
lemma as_failed (N : Ω → Counts) (M : Ω → Marks) (l : Time) (x y : ℤ) (c : ℝ) :
    markMissed N M l x y c = failed N M 0 l (fun j => j = x) (fun _ => 0) y c := by
  ext ω
  simp [failed,delivers,markMissed]

lemma miss_meas (hc : Inputs μ P N M) (l : Time) (x y : ℤ) (c : ℝ) :
    NullMeasurableSet (markMissed N M l x y c) P := by
  rw [as_failed]
  exact meas hc (zero_le : 0 ≤ l) _ _ _ _

omit [MeasurableSpace Ω] in
lemma miss_mono (N : Ω → Counts) (M : Ω → Marks) (l : Time) (x y : ℤ)
    (h : c ≤ C) : markMissed N M l x y c ⊆ markMissed N M l x y C := by
  rintro ω hn ⟨k,hk,hk'⟩
  exact hn ⟨k,hk,h.trans hk'⟩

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

end TetrominoDeposition.Sh.Link.Run
