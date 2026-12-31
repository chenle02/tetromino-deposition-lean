/-
Le Chen. T:sh-order. The sum over m sites of the mean gradient difference. For fixed
clocks the common input is fixed and the stationary profile has mean zero there (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.GradientLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell Ages
open _root_.TetrominoDeposition.Speed (grad)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]

/-- A variable with second moment at most one, on an event of probability at most ε². -/
lemma part_small {b : Profile ℝ × Ω → ℝ} (hb : Integrable b (ν.prod P))
    (hb₂ : Integrable (fun z => b z ^ 2) (ν.prod P)) (h₁ : ∫ z, b z ^ 2 ∂ν.prod P ≤ 1)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) (hp : P.real A ≤ ε ^ 2) :
    Integrable (fun z => A.indicator (fun _ => (1 : ℝ)) z.2 * |b z|) (ν.prod P) ∧
      ∫ z, A.indicator (fun _ => (1 : ℝ)) z.2 * |b z| ∂ν.prod P ≤ ε := by
  set φ : Ω → ℝ := A.indicator fun _ => 1
  have mφ : Measurable φ := measurable_const.indicator hA
  have hφ (ω : Ω) : φ ω = 0 ∨ φ ω = 1 := by
    by_cases h : ω ∈ A
    · exact .inr (indicator_of_mem h _)
    · exact .inl (indicator_of_notMem h _)
  have iφ : Integrable φ P := (integrable_const (1 : ℝ)).indicator hA
  have iφ₂ : Integrable (fun z : Profile ℝ × Ω => φ z.2) (ν.prod P) := iφ.comp_snd ν
  have eφ : ∫ z : Profile ℝ × Ω, φ z.2 ∂ν.prod P = P.real A := by
    rw [integral_fun_snd (μ := ν) (ν := P) φ, integral_indicator hA]
    simp
  have i₁ : Integrable (fun z => φ z.2 * |b z|) (ν.prod P) := by
    refine hb.abs.mono' ((mφ.comp measurable_snd).aestronglyMeasurable.mul
      hb.abs.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    rcases hφ z.2 with h | h <;> rw [h] <;> simp
  have i₂ : Integrable (fun z => ε / 2 * b z ^ 2 + 1 / (2 * ε) * φ z.2) (ν.prod P) :=
    (hb₂.const_mul _).add (iφ₂.const_mul _)
  refine ⟨i₁, (integral_mono i₁ i₂ fun z => ?_).trans ?_⟩
  · change φ z.2 * |b z| ≤ ε / 2 * b z ^ 2 + 1 / (2 * ε) * φ z.2
    rcases hφ z.2 with h | h
    · rw [h]
      have : 0 ≤ ε / 2 * b z ^ 2 := by positivity
      linarith
    · rw [h, ← sq_abs (b z)]
      have e : ε / 2 * |b z| ^ 2 + 1 / (2 * ε) * 1 - 1 * |b z| =
          (ε * |b z| - 1) ^ 2 / (2 * ε) := by
        field_simp
        ring
      have : 0 ≤ (ε * |b z| - 1) ^ 2 / (2 * ε) := by positivity
      linarith
  · rw [integral_add (hb₂.const_mul _) (iφ₂.const_mul _), integral_const_mul,
      integral_const_mul, eφ]
    have a₁ : ε / 2 * ∫ z, b z ^ 2 ∂ν.prod P ≤ ε / 2 :=
      mul_le_of_le_one_right (by positivity) h₁
    have a₂ : 1 / (2 * ε) * P.real A ≤ ε / 2 := by
      calc _ ≤ 1 / (2 * ε) * ε ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ε / 2 := by field_simp
    linarith

/-- The mean gradient difference, from a common input on the event S. -/
theorem bond_sum (h : Clocks P N) {v : ℝ} (hA : AnchorAttains.{u} 0 ν) (hG : AnchorGain.{u} v ν)
    (t : Time) (m : ℕ) (iF : ∀ i : ℤ, Integrable (fun ω => flat (N ω) t i) P)
    (eF : ∀ i : ℤ, ∫ ω, flat (N ω) t i ∂P = ∫ ω, flat (N ω) t 0 ∂P)
    (hb : ∀ i : ℤ, let D := fun z : Profile ℝ × Ω => bond t i (z.1, N z.2)
      Integrable D (ν.prod P) ∧ Integrable (fun z => D z ^ 2) (ν.prod P) ∧
        ∫ z, D z ^ 2 ∂ν.prod P ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) {e : Ω → ℝ} (ie : Integrable e P) (e0 : ∀ ω, 0 ≤ e ω)
    {ε : ℝ} (hε : 0 < ε) (hp : P.real Sᶜ ≤ ε ^ 2)
    (H : ∀ᵐ ω ∂P, ω ∈ S → ∃ x : ℤ, ∀ F : Profile ℝ,
      let U := fun i : ℕ => run 1 (N ω) full 0 F t i - flat (N ω) t i
      (∑ i ∈ Finset.range m, |U (i + 1) - U i|) ≤ U 0 + U m - 2 * F x + 4 * e ω) :
    m * ∫ z, |bond t 0 (z.1, N z.2)| ∂ν.prod P ≤
      2 * (t * v - ∫ ω, flat (N ω) t 0 ∂P) + 4 * ∫ ω, e ω ∂P + m * ε := by
  set φ : Ω → ℝ := Sᶜ.indicator fun _ => 1
  let G := fun z : Profile ℝ × Ω => ∑ i ∈ Finset.range m, |bond t i (z.1, N z.2)|
  let K := fun z : Profile ℝ × Ω => ∑ i ∈ Finset.range m, φ z.2 * |bond t i (z.1, N z.2)|
  let r := fun (i : ℤ) (z : Profile ℝ × Ω) => run 1 (N z.2) full 0 z.1 t i
  let R := fun z : Profile ℝ × Ω =>
    (r 0 z - flat (N z.2) t 0) + (r m z - flat (N z.2) t m) + 4 * e z.2
  have iG : Integrable G (ν.prod P) := integrable_finsetSum _ fun i _ => (hb i).1.abs
  have small (i : ℕ) := part_small (hb i).1 (hb i).2.1 (hb i).2.2 hS.compl hε hp
  have iK : Integrable K (ν.prod P) := integrable_finsetSum _ fun i _ => (small i).1
  have eG : ∫ z, G z ∂ν.prod P = m * ∫ z, |bond t 0 (z.1, N z.2)| ∂ν.prod P := by
    have (i : ℕ) : ∫ z : Profile ℝ × Ω, |bond t i (z.1, N z.2)| ∂ν.prod P =
        ∫ z, |bond t 0 (z.1, N z.2)| ∂ν.prod P :=
      ((bond_same h hA t i).comp (show Measurable fun x : ℝ => |x| by fun_prop)).integral_eq
    rw [integral_finsetSum _ fun (i : ℕ) _ => (hb i).1.abs, Finset.sum_congr rfl fun i _ => this i]
    simp
  have eK : ∫ z, K z ∂ν.prod P ≤ m * ε := by
    rw [integral_finsetSum _ fun (i : ℕ) _ => (small i).1]
    refine (Finset.sum_le_sum fun (i : ℕ) _ => (small i).2).trans_eq ?_
    simp
  have hr (i : ℤ) := run_mean h hA hG t i
  have iE (i : ℤ) : Integrable (fun z : Profile ℝ × Ω => r i z - flat (N z.2) t i) (ν.prod P) :=
    (hr i).1.sub ((iF i).comp_snd ν)
  have eE (i : ℤ) : ∫ z : Profile ℝ × Ω, (r i z - flat (N z.2) t i) ∂ν.prod P =
      t * v - ∫ ω, flat (N ω) t 0 ∂P := by
    rw [integral_sub (hr i).1 ((iF i).comp_snd ν), (hr i).2,
      integral_fun_snd (μ := ν) (ν := P) (fun ω => flat (N ω) t i), eF]
    simp
  have ie' : Integrable (fun z : Profile ℝ × Ω => 4 * e z.2) (ν.prod P) :=
    (ie.comp_snd ν).const_mul 4
  have iR : Integrable R (ν.prod P) := ((iE 0).add (iE m)).add ie'
  have eR : ∫ z, R z ∂ν.prod P =
      2 * (t * v - ∫ ω, flat (N ω) t 0 ∂P) + 4 * ∫ ω, e ω ∂P := by
    have e₁ : ∫ z : Profile ℝ × Ω, 4 * e z.2 ∂ν.prod P = 4 * ∫ ω, e ω ∂P := by
      rw [integral_const_mul, integral_fun_snd (μ := ν) (ν := P) e]
      simp
    have a₁ := integral_add ((iE 0).add (iE m)) ie'
    have a₂ := integral_add (iE 0) (iE m)
    simp only [Pi.add_apply] at a₁
    rw [a₂, eE, eE, e₁] at a₁
    exact a₁.trans (by ring)
  have iD : Integrable (fun z => G z - K z) (ν.prod P) := iG.sub iK
  have key : ∫ z, (G z - K z) ∂ν.prod P ≤ ∫ z, R z ∂ν.prod P := by
    rw [integral_prod_symm _ iD, integral_prod_symm _ iR]
    refine integral_mono_ae iD.integral_prod_right iR.integral_prod_right ?_
    filter_upwards [iD.prod_left_ae, iR.prod_left_ae, (hr 0).1.prod_left_ae,
      (hr m).1.prod_left_ae, good_ae h, H] with ω j₁ j₂ j₃ j₄ hn hω
    have x₀ := excess_nonneg hn hA.2.2.2.1 (profile_mean hA) j₃
    have x₁ := excess_nonneg hn hA.2.2.2.1 (profile_mean hA) j₄
    have eS : ∫ F, R (F, ω) ∂ν = (∫ F, r 0 (F, ω) ∂ν - flat (N ω) t 0) +
        (∫ F, r m (F, ω) ∂ν - flat (N ω) t m) + 4 * e ω := by
      have k₀ : Integrable (fun F => r 0 (F, ω) - flat (N ω) t 0) ν := j₃.sub (integrable_const _)
      have k₁ : Integrable (fun F => r m (F, ω) - flat (N ω) t m) ν := j₄.sub (integrable_const _)
      have a₁ := integral_add (k₀.add k₁) (integrable_const (μ := ν) (4 * e ω))
      have a₂ := integral_add k₀ k₁
      have a₃ := integral_sub j₃ (integrable_const (μ := ν) (flat (N ω) t 0))
      have a₄ := integral_sub j₄ (integrable_const (μ := ν) (flat (N ω) t m))
      simp only [Pi.add_apply] at a₁
      rw [a₂, a₃, a₄] at a₁
      simpa using a₁
    by_cases hs : ω ∈ S
    · obtain ⟨x, hx⟩ := hω hs
      have ix := hA.2.2.2.1 x
      have hle (F : Profile ℝ) : G (F, ω) - K (F, ω) ≤ R (F, ω) - 2 * F x := by
        have z : φ ω = 0 := indicator_of_notMem (notMem_compl_iff.mpr hs) _
        have z' : K (F, ω) = 0 := by simp only [K, z, zero_mul, Finset.sum_const_zero]
        have s : G (F, ω) = ∑ i ∈ Finset.range m,
            |(run 1 (N ω) full 0 F t (i + 1 : ℕ) - flat (N ω) t (i + 1 : ℕ)) -
              (run 1 (N ω) full 0 F t i - flat (N ω) t i)| := by
          refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
          simp only [bond, grad, flat]
          push_cast
          ring
        rw [z', s]
        have := hx F
        simp only [Nat.cast_zero] at this
        change _ ≤ (run 1 (N ω) full 0 F t 0 - flat (N ω) t 0) +
          (run 1 (N ω) full 0 F t m - flat (N ω) t m) + 4 * e ω - 2 * F x
        linarith
      have a := integral_mono j₁ (j₂.sub (ix.const_mul 2)) hle
      have a' := integral_sub j₂ (ix.const_mul 2)
      rw [integral_const_mul, profile_mean hA, mul_zero, sub_zero] at a'
      exact a.trans_eq a'
    · have o : φ ω = 1 := indicator_of_mem hs _
      have z (F : Profile ℝ) : G (F, ω) - K (F, ω) = 0 := by
        simp only [G, K, o, one_mul, sub_self]
      change ∫ F, (G (F, ω) - K (F, ω)) ∂ν ≤ ∫ F, R (F, ω) ∂ν
      simp only [z, integral_zero]
      rw [eS]
      have := e0 ω
      linarith
  rw [integral_sub iG iK, eG, eR] at key
  linarith

end TetrominoDeposition.Sh.InverseScale
