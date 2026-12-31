/-
Le Chen. A small stationary rise on a short spatial interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSteerSmall
import TetrominoDeposition.Ages.StationaryEvolve
import TetrominoDeposition.Ages.TransferLayers
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

/-- With the profile fixed, the maximizing site may be tested against fresh clocks. -/
private lemma test_site (G : X.GapSetup ν cap) {τ b : ℝ} (hτ : 0 ≤ τ)
    (hb : 0 ≤ b) {i : ℤ} (hs : 3/4 ≤ X.law.real (X.success 0 τ 0 b i 0))
    {P : Profile ℝ} (hp : P 0 = 0) (hi : Integrable (fun ω => |X.current τ 0 (P,ω)|) X.law) :
    3/4 * max (P i) 0 ≤ (∫ ω, |X.current τ 0 (P,ω)| ∂X.law) + b := by
  have hm := (success_reads G.line G.kernel le_rfl hτ 0 b i 0).nullSet (X.clock_cut G.line _).1
  have hj : Integrable (fun ω => |X.current τ 0 (P,ω)| + b) X.law :=
    hi.add (integrable_const b)
  have hle : (∫ _ in X.success 0 τ 0 b i 0, max (P i) 0 ∂X.law) ≤
      ∫ ω, |X.current τ 0 (P,ω)| + b ∂X.law := by
    refine (integral_mono_ae (integrable_const _) hj.integrableOn ?_).trans
      (setIntegral_le_integral hj (Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) hb))
    filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae G.kernel.1] with ω he hω
    obtain ⟨q,hq,hq'⟩ := he
    have hw := (evolve_output G.line hω.1 hω.2 τ P 0).1 i q hq
    refine max_le ?_ (add_nonneg (abs_nonneg _) hb)
    exact le_trans (b := X.current τ 0 (P,ω) + b)
      (by simp only [current]; linarith only [hp,hw,hq']) (add_le_add (le_abs_self _) le_rfl)
  rw [setIntegral_const,smul_eq_mul,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] at hle
  exact (mul_le_mul_of_nonneg_right hs (le_max_right _ _)).trans hle

lemma small_rise (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ᶠ t : ℝ in atTop, ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, |(i:ℝ)| ≤ ρ*X.width 0 (1/8) cap t) →
      (∫ P, max (F.sup' hF P) 0 ∂ν) ≤ ε*X.envelope 0 (1/8) t := by
  have hν := G.limit.1
  have he' : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,_,hs⟩ := G.small_steer he'
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with t ht hs'
  obtain ⟨τ,hτ,hsteer,hcost⟩ := hs'
  intro F hF hw
  let b := ε/3 * X.envelope 0 (1/8) t
  have hb : 0 ≤ b := (mul_pos he' (G.B_pos ht)).le
  have hi := ((G.inv.2 τ hτ.1).2 0).1.abs
  have hj : Integrable (fun P => max (F.sup' hF P) 0) ν :=
    (transfer_sup_integrable (S := fun i (P : Profile ℝ) => P i)
      (fun i => (G.inv.1 i).1) F hF).pos_part
  have hle : (∫ P, 3/4 * max (F.sup' hF P) 0 ∂ν) ≤
      ∫ P, (∫ ω, |X.current τ 0 (P,ω)| ∂X.law) + b ∂ν := by
    refine integral_mono_ae (hj.const_mul _) (hi.integral_prod_left.add (integrable_const _)) ?_
    filter_upwards [G.limit.2.1,hi.prod_right_ae] with P hP hi'
    obtain ⟨i,hiF,heq⟩ := Finset.exists_mem_eq_sup' hF P
    simp only [heq]
    exact test_site G hτ.1 hb (hsteer i 0 (by simpa only [Int.cast_zero,sub_zero] using hw i hiF))
      hP hi'
  rw [integral_const_mul,integral_add hi.integral_prod_left (integrable_const _),
    integral_const,probReal_univ,one_smul,← integral_prod _ hi] at hle
  unfold b at hle hb
  linarith only [hle,hcost,hb]

end TetrominoDeposition.Ages.Diagram.GapSetup
