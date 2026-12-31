/- Le Chen. X1b. An integrable fourth power for a common spatial envelope. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Safe
public import TetrominoDeposition.Sh.VacancyLaws.Cost
public import TetrominoDeposition.Sh.VacancyLaws.Full
public import TetrominoDeposition.Sh.VacancyLaws.Trial
import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Bound
open MeasureTheory
open scoped ENNReal NNReal
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def weight (i : ℤ) := 1 / (1+|(i:ℝ)|)^4

lemma weights : Summable weight := by
  refine Summable.of_norm_bounded_eventually (g := fun i : ℤ => 1 / |(i:ℝ)| ^ (4:ℕ)) ?_ ?_
  · simpa only [Even.pow_abs (show Even 4 by decide)] using
      Real.summable_one_div_int_pow.2 (show 1 < (4:ℕ) by decide)
  filter_upwards [(finite_singleton (0:ℤ)).compl_mem_cofinite] with i hi
  have hi' : 0 < |(i:ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hi)
  unfold weight
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

lemma envelope (f : ℤ → Ω → ℝ) (C : ℝ)
    (h : ∀ i, MemLp (f i) 4 P ∧ eLpNorm (f i) 4 P ≤ ENNReal.ofReal C) :
    ∃ U : Ω → ℝ, Integrable (fun x => (U x)^4) P ∧
      ∀ᵐ x ∂P, 1 ≤ U x ∧ ∀ i, |f i x| ≤ U x*(1+|(i:ℝ)|) := by
  let F (i : ℤ) (x : Ω) := ENNReal.ofReal (weight i) * ‖f i x‖ₑ ^ (4:ℕ)
  let Z (x : Ω) := ∑' i, F i x
  have fm (i : ℤ) : AEMeasurable (F i) P :=
    aemeasurable_const.mul ((h i).1.aestronglyMeasurable.aemeasurable.eNorm.pow_const _)
  have zm : AEMeasurable Z P := AEMeasurable.tsum fm
  have zf : (∫⁻ x, Z x ∂P) ≠ ⊤ := by
    unfold Z
    rw [lintegral_tsum fm]
    apply ne_of_lt
    apply lt_of_le_of_lt (b := ∑' i, ENNReal.ofReal (weight i) * ENNReal.ofReal C ^ 4)
    · apply tsum_le_tsum
      intro i
      dsimp only [F]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have e := eLpNorm_nnreal_pow_eq_lintegral (p := 4) (by norm_num) (h i).1.aestronglyMeasurable
      norm_num at e
      rw [← e]
      gcongr
      exact (h i).2
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg
      (fun i => by unfold weight; positivity) weights]
    finiteness
  let U (x : Ω) := Real.sqrt (Real.sqrt (1+(Z x).toReal))
  have hu (x : Ω) : U x ^ 4 = 1 + (Z x).toReal := by
    unfold U
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine ⟨U,((integrable_const 1).add (integrable_toReal_of_lintegral_ne_top zm zf)).congr
    (Filter.Eventually.of_forall fun x => (hu x).symm),?_⟩
  filter_upwards [ae_lt_top' zm zf] with x hx
  have hn : 0 ≤ U x := Real.sqrt_nonneg _
  refine ⟨le_of_pow_le_pow_left₀ (n := 4) (by decide) hn (by rw [one_pow,hu]; simp),?_⟩
  intro i
  have e := ENNReal.toReal_mono hx.ne (show F i x ≤ Z x from le_tsum (fun j => F j x) i)
  unfold F weight at e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_pow,
    toReal_eNorm,Real.norm_eq_abs,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at e
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,hu]
  exact e.trans (by gcongr; simp)

end Bound

open Vacancy.Bound MeasureTheory
universe u


lemma Bound.source_bound (A : Sources) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, |(A.site i:ℝ)| + |A.offer i| ≤ D := by
  obtain ⟨D,h⟩ := (finite_range (fun i => |(A.site i:ℝ)| + |A.offer i|)).bddAbove
  exact ⟨max 1 D,le_max_left _ _,fun i => (h (mem_range_self i)).trans (le_max_right _ _)⟩

theorem domination : Domination.{u} := by
  intro _ hQ Ω _ P _ N hN T _ A B _
  obtain ⟨C,_,hm⟩ := hQ.2.2.2.1.1 4 (T:ℝ)
  have hm' := (hm 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN ⟨(0,T),bot_le⟩ (by simp [span])).1
  obtain ⟨U,hu,he⟩ := envelope (fun i ω => flat (N ω) T i) C (P := P)
    (fun i => by simpa [flat] using hm' i .output 0)
  obtain ⟨a,ha,hA⟩ := source_bound A
  obtain ⟨b,hb,hB⟩ := source_bound B
  let L := a+b
  have hl : 1 ≤ L := by unfold L; linarith
  let K (ω : Ω) := 4*L*U ω
  refine ⟨fun ω => 200*K ω^4,?_,?_⟩
  · simp only [K,mul_pow]
    exact (((hu.const_mul (L^4)).const_mul (4^4:ℝ)).const_mul 200).congr
      (Filter.Eventually.of_forall fun ω => by dsimp; ring)
  filter_upwards [he,hQ.1.2 Ω P N hN] with ω h g
  obtain ⟨h₁,h₂⟩ := h
  have hl' : L ≤ L*U ω := by nlinarith
  have hu' : U ω ≤ L*U ω := by nlinarith
  have hk : U ω ≤ K ω := by unfold K; nlinarith
  have aux (E : Sources) (hE : ∀ i, |(E.site i:ℝ)| + |E.offer i| ≤ L) (i : Fin E.size) :
      |(E.site i:ℝ)| + |E.offer i| + |flat (N ω) T (E.site i)| ≤ K ω := by
    have hi : |(E.site i:ℝ)| ≤ L := by linarith [hE i, abs_nonneg (E.offer i)]
    unfold K
    nlinarith [hE i,h₂ (E.site i)]
  refine ⟨by positivity,fun s _ b' => ?_⟩
  obtain ⟨hc,hi⟩ := Observe.face_span T s
  exact cost (bounded g.1 A B hc hi)
    (prefix_bound g.1 A hc hi (aux A fun i => by unfold L; linarith [hA i]))
    (prefix_bound g.1 B hc hi (aux B fun i => by unfold L; linarith [hB i]))
    (fun i v e => (suffix g.1 hc hi i v e).trans ((h₂ i).trans (by gcongr))) (h₁.trans hk) b'

end TetrominoDeposition.Sh.Vacancy
