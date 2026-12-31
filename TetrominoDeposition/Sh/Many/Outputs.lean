/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Select one high
output from the stopped record and attach a future route. Adapted from Cell/HighOutput,
HighSiteChoice, FutureSiteBound, ExtendedScore and TwoOutputTest.
-/
module

public import TetrominoDeposition.Sh.Many.Join

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m b₀ ν g T V B C L : ℝ}

def outputs (N : Ω → Counts) (M : Ω → Marks) (t s : Time) (w : ℝ)
    (G : ℤ → Prop) (c : ℝ) :=
  {ω | ∃ z, G z ∧ c < lineScore (N ω) (M ω) z (spanWindow t s) .output w}

lemma outputs_meas (hc : Inputs μ P N M)
    (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) :
    NullMeasurableSet (outputs N M t s w G c) P := by
  have hA := test_exists (p:=fun r z => r ∈ highSite t s w G c z) (high_site_meas t s w G c)
  refine ((((atCut_meas (t+s)).comp (record_meas hc)) hA).nullMeasurableSet.congr ?_)
  filter_upwards [search_event hc.1] with ω h
  exact exists_congr (high_site_iff h.1 h.2 (M ω) t s w G c)

lemma select_high (hc : Inputs μ P N M)
    (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) :
    ∃ J : Ω → ℤ, IndepFun J (resumeAt (t+s) ∘ recordOf N M) P ∧
      Measurable J ∧ ∀ᵐ ω ∂P, ω ∈ outputs N M t s w G c →
        G (J ω) ∧ c < lineScore (N ω) (M ω) (J ω) (spanWindow t s) .output w := by
  obtain ⟨F,hF,h⟩ := choose_test_site _ (high_site_meas t s w G c)
  let R := atCut (t+s) ∘ recordOf N M
  refine ⟨F ∘ R,(cut_inputs hc (t+s)).1.comp hF measurable_id,
    hF.comp ((atCut_meas _).comp (record_meas hc)),?_⟩
  filter_upwards [search_event hc.1] with ω hn
  have eq := high_site_iff hn.1 hn.2 (M ω) t s w G c
  rintro ⟨z,hz⟩
  exact (eq _).mp (h (R ω) ⟨z,(eq _).mpr hz⟩)

lemma future_bound (hc : Inputs μ P N M)
    {J : Ω → ℤ} (hi : IndepFun J (resumeAt t ∘ recordOf N M) P)
    (hm : Measurable J) (G : ℤ → Prop) (F : ℤ → ℤ) (U : ℤ → ℝ) (hD : 0 ≤ D)
    (hb : ∀ z, G z → P.real (rawMiss N M t s z (F z) (U z)) ≤ D) :
    P.real {ω | G (J ω) ∧ ω ∈ rawMiss N M t s (J ω) (F (J ω)) (U (J ω))} ≤ D := by
  classical
  let A := fun z => if G z then (connectsAt s z (F z) (U z))ᶜ else ∅
  have hA (z : ℤ) : MeasurableSet (A z) := by
    unfold A
    split
    · exact (connects_meas _ _ _ _).compl
    · exact MeasurableSet.empty
  have hu (z : ℤ) :
      P.real ((resumeAt t ∘ recordOf N M) ⁻¹' A z) ≤ D := by
    unfold A
    split
    · next h =>
      rw [measureReal_congr (raw_failure hc t s z (F z) (U z))]
      exact hb z h
    · simpa using hD
  refine le_trans (real_event_le ?_) (countable_choice_bound hi hm A hA hD hu)
  filter_upwards [search_event hc.1] with ω hn h
  simp only [A,ite_eq_left h.1]
  exact (not_congr (connects_after hn.1 (M ω) t s (J ω) (F (J ω)) (U (J ω)))).mpr h.2

lemma propagate {b : Marks} (hn : good n) (hd : exactDepth n)
    (hp : (s:ℝ)*v w + 56*e < lineScore n b x (spanWindow t s) .output (m+w))
    (hl : tiltLoss v a s ((x:ℝ)-y) w ≤ e)
    (hs : ∃ k ∈ weightsAt n b (t+s) (t+s+s) x y,
      bestValue v a s ((x:ℝ)-y) - 54*e - m*((x:ℝ)-y) ≤ (k:ℝ)) :
    ((s+s:Time):ℝ)*v w+e < lineScore n b y (spanWindow t (s+s)) .output (m+w) := by
  obtain ⟨k,hk,hk'⟩ := hs
  refine lt_of_lt_of_le ?_ (extension_score hn hd _ _ _ _ _ _ hk)
  rw [NNReal.coe_add]
  unfold tiltLoss objective at hl
  linarith only [hp,hl,hk']

def high (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (v : ℝ → ℝ)
    (t s : Time) (w e : ℝ) (y : ℤ) :=
  {ω | (s:ℝ)*v w+e < lineScore (N ω) (M ω) y (spanWindow t s) .output (m+w)}

lemma two_tests (hc : Inputs μ P N M)
    (G : ℤ → Prop) (F : ℤ → ℤ) (y : ℤ) (hD : 0 ≤ D)
    (hF : ∀ z, G z → (F z = y ∨ F z = y+1) ∧ tiltLoss v a s ((z:ℝ)-F z) w ≤ e)
    (hlink : ∀ z i : ℤ, tiltLoss v a s ((z:ℝ)-i) w ≤ e →
      P.real (rawMiss N M (t+s) s z i (bestValue v a s ((z:ℝ)-i)-54*e-m*((z:ℝ)-i))) ≤ D)
    (hscore : ∀ i, P.real (high N M m v t (s+s) w e i) ≤ C) :
    P.real (outputs N M t s (m+w) G ((s:ℝ)*v w+56*e)) ≤ D+2*C := by
  obtain ⟨J,hi,hm,hj⟩ := select_high hc t s (m+w) G ((s:ℝ)*v w+56*e)
  let U := fun z : ℤ => bestValue v a s ((z:ℝ)-F z)-54*e-m*((z:ℝ)-F z)
  have hf := future_bound hc hi hm G F U hD (fun z h => hlink z _ (hF z h).2)
  let A := high N M m v t (s+s) w e
  have h₂ : P.real (A y ∪ A (y+1)) ≤ 2*C :=
    (measureReal_union_le _ _).trans (by rw [two_mul]; exact add_le_add (hscore _) (hscore _))
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add hf h₂))
  filter_upwards [search_event hc.1,hj] with ω hn hw hh
  obtain ⟨hg,hh'⟩ := hw hh
  by_cases h : ω ∈ rawMiss N M (t+s) s (J ω) (F (J ω)) (U (J ω))
  · exact .inl ⟨hg,h⟩
  have he : ω ∈ A (F (J ω)) :=
    propagate hn.1 hn.2 hh' (hF _ hg).2 (not_not.mp h)
  rcases (hF _ hg).1 with h₁|h₁
  · rw [h₁] at he
    exact .inr (.inl he)
  rw [h₁] at he
  exact .inr (.inr he)

end TetrominoDeposition.Sh.Link.Many
