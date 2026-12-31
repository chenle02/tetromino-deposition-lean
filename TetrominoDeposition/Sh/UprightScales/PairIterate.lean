/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Repeated directed choices at a common
duration. Book, Chapter 20. Adapted from Sh/Scales/PairIterate.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairMoment

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

variable {θ : ℝ}

def cost (θ c B w D v a b : ℝ) (t : Time) (k : ℕ) :=
  Real.exp (θ*(a/w) - k*(θ*c/2)) + Real.exp (θ*((b-t*v)/D) + k*B)

lemma chain (I : AnchorLayer.{u}) (H : Clocks P N)
    (hw : 0 < w) (hd : 0 < D) (ht : 0 < θ) (hs : Step P N r v D w σ θ c B) (j : ℕ) :
    ∀ a b : ℝ, P.real (field N ⁻¹' (reach (j*r) σ a b)ᶜ) ≤
      cost θ c B w D v a b (j*r) j := by
  induction j with
  | zero =>
    intro a b
    simp only [cost,Nat.cast_zero,NNReal.coe_zero,zero_mul,sub_zero,add_zero]
    by_cases he : a ≤ 0 ∧ b ≤ 0
    · refine le_trans (mono_ae ?_) (show P.real (∅ : Set Ω) ≤ _ by
        rw [measureReal_empty]; positivity)
      filter_upwards [(fields I H).1] with ω hn hω
      apply (hω _).elim
      refine ⟨0,by simpa using he.1,(hit_zero hn _ _ _ _).mpr ?_⟩
      rw [best_instant hn,ite_eq_left rfl,← WithBot.coe_zero,WithBot.coe_le_coe]
      exact he.2
    push Not at he
    refine measureReal_le_one.trans ?_
    rcases le_or_gt a 0 with ha|ha
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.one_le_exp_iff.mpr (mul_pos ht (div_pos (he ha) hd)).le)
    · exact le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr (mul_pos ht (div_pos ha hw)).le)
        (Real.exp_pos _).le
  | succ j ih =>
    intro a b
    let s : Time := j*r
    obtain ⟨Z,hm,h₁,h₂,h₃,h₄⟩ := hs
    let Y := fun ω => Real.exp (θ*(-σ*(Z ω:ℝ)/w))
    let Q := fun ω => Real.exp (θ*((r*v - mark N r Z ω)/D))
    let L := θ*(a/w) - j*(θ*c/2)
    let R := θ*((b-((s+r : Time) : ℝ)*v)/D) + j*B
    let f := fun ω => Real.exp L * Y ω + Real.exp R * Q ω
    have hf : Integrable f P := (h₁.const_mul _).add (h₃.const_mul _)
    rw [Nat.cast_succ,add_mul,one_mul]
    have he : P.real (field N ⁻¹' (reach (s+r) σ a b)ᶜ) ≤ ∫ ω, f ω ∂P := by
      refine le_trans (mono_ae ?_) (pair_prob I H (joined_m s r σ a b).compl hf ?_)
      · filter_upwards [(fields I H).1] with ω hn hω h' using hω (glue hn h')
      filter_upwards [hm] with ω hω
      let a' := a-σ*(Z ω:ℝ)
      let b' := b-mark N r Z ω
      have hj := ih a' b'
      rw [← eq_law ((fields I H).2.1 (Z ω)) (reach_m _ _ _ _).compl] at hj
      refine le_trans (measureReal_mono ?_) (hj.trans_eq ?_)
      · exact fun u h' h'' => h' (joint_lift hω h'')
      unfold cost f Y Q L R a' b'
      rw [← Real.exp_add,← Real.exp_add,NNReal.coe_add]
      change _ + Real.exp (θ*((b-mark N r Z ω-(s:ℝ)*v)/D) + j*B) = _
      congr 2 <;> ring
    refine he.trans ?_
    unfold f Y Q
    rw [integral_add (h₁.const_mul _) (h₃.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le)).trans_eq ?_
    unfold cost L R s
    rw [← Real.exp_add,← Real.exp_add,Nat.cast_succ]
    congr 2 <;> ring

lemma directed (hc : 0 < c) (C : ℝ) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), AnchorLayer.{u} → Clocks P N →
      ∀ (r : Time) (v D w σ : ℝ), 0 < w → 0 < D → |σ| = 1 →
      Choice.{u} v r D w C c σ → ∀ j : ℕ,
      P.real (field N ⁻¹' (reach (j*r) σ (c/4*(j*w)) (((j*r : Time):ℝ)*v - j*A*D))ᶜ)
        ≤ 2 * Real.exp (-(d*j)) := by
  let M := choiceExpConstant c C 2
  have hM : 0 < M := choiceExpConstant_pos _ _ _
  let θ := min (c/4) (c/2/M)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ*M ≤ c/2 := (le_div_iff₀ hM).mp (min_le_right _ _)
  let d := θ*c/4
  let B := choiceExpConstant c C 0
  let A := (B+d)/θ
  have hd : 0 < d := by unfold d; positivity
  have hB : 0 < B := choiceExpConstant_pos _ _ _
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,d,hA,hd,?_⟩
  intro Ω _ P _ N I H r v D w σ hw hD hσ h j
  have hs := step_of_choice I H hσ hc ht (min_le_left _ _) ht' hw hD h
  refine le_trans (chain I H hw hD ht hs j _ _) (le_of_eq ?_)
  unfold cost
  rw [two_mul]
  have he : θ*A = B+d := mul_div_cancel₀ _ ht.ne'
  congr 2
  · unfold d
    field_simp
    ring
  · rw [sub_right_comm,sub_self,zero_sub,neg_div,mul_div_cancel_right₀ _ hD.ne']
    change θ * -(j*A) + j*B = _
    linarith only [congrArg (fun u : ℝ => (j:ℝ)*u) he]

end TetrominoDeposition.Sh.UprightScales.Compare
