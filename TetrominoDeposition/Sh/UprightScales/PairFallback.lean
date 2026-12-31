/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Quadratic fallback on exceptional clock
samples. Book, Chapter 20. Adapted from Sh/Scales/PairFallback.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairVariation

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
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {n : ℕ} {R : ℝ}

omit [MeasurableSpace Ω] in
lemma fallback (N : Ω → Counts) (n : ℕ) (x : Profile ℝ × Ω) (ht : (0:ℝ) < T) :
    TV N T n x ≤ squares N T n x / T + n*(T:ℝ) := by
  unfold TV squares
  rw [Finset.sum_div,← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const,
    Finset.card_range,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_le_iff_le_add,le_div_iff₀ ht]
  nlinarith only [sq_nonneg (delta N T i x - T),sq_nonneg (delta N T i x)]

lemma avg_fallback (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (ht : (0:ℝ) < T) (hi : Integrable (TV N T n) (ν.prod P))
    (hs : Integrable (squares N T n) (ν.prod P)) :
    ∀ᵐ ω ∂P, avg ν (excess N T n) ω ≤ avg ν (squares N T n) ω / T + n*(T:ℝ) := by
  have := V.attains.1
  filter_upwards [hi.prod_left_ae,hs.prod_left_ae,
    (data I V H T 0).2.2.2.2.1.prod_left_ae,(data I V H T n).2.2.2.2.1.prod_left_ae,
    avg_nonneg I V H T 0,avg_nonneg I V H T n] with ω it isq iu iv hu hv
  have hh := integral_mono it ((isq.div_const (T:ℝ)).add (integrable_const (n*(T:ℝ))))
    (fun p => fallback N n (p,ω) ht)
  simp only [Pi.add_apply] at hh
  rw [integral_add (isq.div_const _) (integrable_const _),integral_div,
    integral_const,probReal_univ,one_smul] at hh
  unfold avg at *
  unfold excess
  rw [integral_sub (it.sub' iu) iv,integral_sub it iu]
  exact (sub_le_self _ hv).trans ((sub_le_self _ hu).trans hh)

lemma crude (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (hR : Integrable (fun z => delta N T 0 z ^ 2) (ν.prod P) ∧
      (∫ z, delta N T 0 z ^ 2 ∂ν.prod P) ≤ R) : err P N ν T ≤ 1 + R := by
  have := V.attains.1
  have he := integral_mono (delta_int I V H T 0) ((integrable_const 1).add hR.1)
    (fun x => by simp only [Pi.add_apply]; nlinarith only [sq_nonneg (delta N T 0 x-1),sq_nonneg (delta N T 0 x)])
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_const _) hR.1,integral_const,probReal_univ,one_smul] at he
  exact he.trans (by gcongr; exact hR.2)

end TetrominoDeposition.Sh.UprightScales.Compare
