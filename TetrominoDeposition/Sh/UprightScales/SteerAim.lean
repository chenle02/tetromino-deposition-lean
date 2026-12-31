/-
Le Chen. I4a, following SQ1 Q4c. Adding an independent step to a squared-error estimate.
Adapted for the anchor field from this project's Ages modules, SteerVariance, SteerAim,
SteerRepeat. Adapted from Sh/Scales/SteerAim.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerFresh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (tail_moments tailMomentConstant)
section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {Z Y : Ω → ℤ} {k K u s D w : ℝ}

lemma steer_square (hg : X.GoodStart k K u s D w Y) (hc : 0 < k) (hw : 0 < w)
    (x m : ℝ) :
    Integrable (fun ω => (x - (Y ω:ℝ) - m)^2) X.law ∧
    (∫ ω, (x - (Y ω:ℝ) - m)^2 ∂X.law) ≤
      (x - (m + ∫ v, (Y v:ℝ) ∂X.law))^2 + (tailMomentConstant k K * w)^2 := by
  let b := x - m
  have ht (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z*w < |(Y ω:ℝ)|} ≤ K * Real.exp (-k*z) := by
    refine le_trans (measureReal_mono ?_) (hg.2 z hz)
    exact fun _ hω => Or.inl hω
  obtain ⟨_,hi',_,hb⟩ := tail_moments hg.1.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc hw ht
  simp only [sq_abs] at hi' hb
  have he : (fun ω => (x - (Y ω:ℝ) - m)^2) =
      (fun ω => b^2 + (Y ω:ℝ)^2 - 2*b*(Y ω:ℝ)) := by
    funext ω
    unfold b
    ring
  have ha : Integrable (fun ω => b^2 + (Y ω:ℝ)^2) X.law := (integrable_const _).add hi'
  rw [he]
  refine ⟨ha.sub (hg.1.const_mul (2*b)),?_⟩
  rw [integral_sub ha (hg.1.const_mul (2*b)),integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul,integral_const_mul]
  unfold b
  linarith only [hb,sq_nonneg (∫ v, (Y v:ℝ) ∂X.law)]

lemma steer_variance (hl : IdentDistrib Z Y X.law X.law) (hg : X.GoodStart k K u s D w Y)
    (hc : 0 < k) (hw : 0 < w) (δ x m S R : ℝ) :
    Integrable (fun ω => δ + ((x - (Z ω:ℝ) - m)^2 + S)/R^2) X.law ∧
    (∫ ω, δ + ((x - (Z ω:ℝ) - m)^2 + S)/R^2 ∂X.law) ≤
      δ + ((x - (m + ∫ v, (Y v:ℝ) ∂X.law))^2 +
        (S + (tailMomentConstant k K * w)^2))/R^2 := by
  obtain ⟨hi,hb⟩ := steer_square hg hc hw x m
  let F (i : ℤ) := δ + ((x - (i:ℝ) - m)^2 + S)/R^2
  have he := hl.comp (measurable_of_countable F)
  have hs : Integrable (fun ω => (x - (Y ω:ℝ) - m)^2 + S) X.law :=
    hi.add (integrable_const _)
  have hd := hs.div_const (R^2)
  have hY : Integrable (F ∘ Y) X.law := (integrable_const δ).add hd
  refine ⟨he.integrable_iff.mpr hY,he.integral_eq.le.trans ?_⟩
  simp only [Function.comp_apply,F]
  rw [integral_add (integrable_const _) hd,integral_div,integral_add hi (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hb]) (sq_nonneg R))

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def Aim (X : Diagram Ω) (u a B δ m S R : ℝ) : Prop :=
  ∀ x : ℤ, X.law.real (X.failure 0 a u B x 0) ≤ δ + (((x:ℝ)-m)^2+S)/R^2

variable {u a B δ m S R k K s D w z : ℝ} {f : Counts → ℤ}

lemma aim_of_box (hR : 0 < R) (hd : 0 ≤ δ)
    (hp : ∀ x : ℤ, |(x:ℝ)-m| ≤ R → X.law.real (X.failure 0 a u B x 0) ≤ δ) :
    X.Aim u a B δ m 0 R := by
  intro x
  rw [add_zero]
  by_cases hx : |(x:ℝ)-m| ≤ R
  · exact (hp _ hx).trans (le_add_of_nonneg_right (by positivity))
  refine measureReal_le_one.trans (le_add_of_nonneg_of_le hd ((one_le_div (by positivity)).mpr ?_))
  simpa only [sq_abs] using pow_le_pow_left₀ hR.le (le_of_not_ge hx) 2

lemma Aim.step (hp : X.Aim u a B δ m S R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f)
    (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) :
    X.Aim u (a+s) (B+z*D) (δ+K*Real.exp (-k*z))
      (m+∫ v, (f (X.record s v):ℝ) ∂X.law) (S+(tailMomentConstant k K*w)^2) R := by
  intro x
  let Z := X.chosen f a s
  let A := fun i => X.failure 0 a u B x i
  let g := fun i : ℤ => δ + (((x:ℝ)-i-m)^2+S)/R^2
  have hl := chosen_law h X a s hf
  obtain ⟨hi,he⟩ := steer_variance hl hg hc hw δ x m S R
  have h₁ : X.law.real {ω | ω ∈ A (Z ω)} ≤ ∫ ω, g (Z ω) ∂X.law := by
    refine picked_cost (g := g) (A := A) hl.aemeasurable_fst
      (chosen_indep h X a s hf) ?_ hi ?_
    · intro i
      simpa only [zero_add] using! (success_reads h hk le_rfl ha u B x i).compl
    intro i
    unfold A g
    rw [failure_law h hk]
    simpa only [Int.cast_sub] using hp (x-i)
  have h₂ := chosen_loss h hk a hf hg hz
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (h₁.trans he) h₂).trans_eq (add_right_comm _ _ _)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω h'
  by_contra hn
  have ht := not_or.mp hn
  exact h' (success_join (not_not.mp ht.1) (not_not.mp ht.2) hω.1 ha hs)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {u a B δ m S R k K s D w z : ℝ} {f g : Counts → ℤ}

lemma Aim.repeat_choice (hp : X.Aim u a B δ m S R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f)
    (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) (n : ℕ) :
    X.Aim u (a+n*s) (B+n*(z*D)) (δ+n*(K*Real.exp (-k*z)))
      (m+n*(∫ v, (f (X.record s v):ℝ) ∂X.law)) (S+n*(tailMomentConstant k K*w)^2) R := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using
      ih.step h hk (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hs)) hs hf hg hc hw hz

lemma Aim.split (hp : X.Aim u a B δ m 0 R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f) (hg : Measurable g)
    (hf' : X.GoodStart k K u s D w (f ∘ X.record s))
    (hg' : X.GoodStart k K u s D w (g ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) {n j : ℕ} (hj : j ≤ n) :
    X.Aim u (a+n*s) (B+n*(z*D)) (δ+n*(K*Real.exp (-k*z)))
      (m+(j*(∫ v, (f (X.record s v):ℝ) ∂X.law) +
        ((n-j:ℕ):ℝ)*(∫ v, (g (X.record s v):ℝ) ∂X.law))) (n*(tailMomentConstant k K*w)^2) R := by
  have h₁ := hp.repeat_choice h hk ha hs hf hf' hc hw hz j
  have h₂ := h₁.repeat_choice h hk (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hs))
    hs hg hg' hc hw hz (n-j)
  have he (x : ℝ) : j*x+((n-j:ℕ):ℝ)*x = n*x := by rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le hj]
  simpa only [zero_add,add_assoc,he] using h₂

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
