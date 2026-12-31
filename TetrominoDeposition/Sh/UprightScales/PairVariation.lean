/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Conditional variation of the difference of
the profiles. Book, Chapter 20. Adapted from Sh/Scales/PairVariation.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairCommon
public import TetrominoDeposition.Sh.UprightScales.PairSquare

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

def TV (N : Ω → Counts) (T : Time) (n : ℕ) (z : Profile ℝ × Ω) :=
  ∑ i ∈ Finset.range n, delta N T i z

def squares (N : Ω → Counts) (T : Time) (n : ℕ) (z : Profile ℝ × Ω) :=
  ∑ i ∈ Finset.range n, delta N T i z ^ 2

def excess (N : Ω → Counts) (T : Time) (n : ℕ) (z : Profile ℝ × Ω) :=
  TV N T n z - U N T 0 z - U N T n z

def avg (ν : Measure (Profile ℝ)) (F : Profile ℝ × Ω → ℝ) (ω : Ω) := ∫ p, F (p,ω) ∂ν

def err (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ)) (t : Time) :=
  ∫ z, delta N t 0 z ∂ν.prod P

lemma avg_eq {F : Profile ℝ × Ω → ℝ} [IsProbabilityMeasure ν]
    (h : Integrable F (ν.prod P)) : ∫ ω, avg ν F ω ∂P = ∫ z, F z ∂ν.prod P :=
  (integral_prod_symm _ h).symm

lemma avg_nonneg (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time) (i : ℤ) :
    ∀ᵐ ω ∂P, 0 ≤ avg ν (U N t i) ω := by
  have := V.attains.1
  filter_upwards [(fields I.1 H).1,(data I V H t i).2.2.2.2.1.prod_left_ae] with ω hn hi
  have ht : (0:Time) ≤ t := bot_le
  obtain ⟨x,q,hq,he⟩ := (run_best (3/4) full hn ht 0 i).2
  rw [Pi.zero_apply,zero_add] at he
  rw [← coord_mean V x]
  refine integral_mono (V.attains.2.2.2.1 x) hi ?_
  intro p
  have hu := (run_best (3/4) full hn ht p i).1 x q hq
  simp only [U,Y,flatAt,Upright.field,flat_score_eq_run hn,he]
  linarith only [hu]

lemma variation_data (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (T : Time) (n : ℕ)
    (hR : Integrable (fun z => delta N T 0 z ^ 2) (ν.prod P) ∧
      (∫ z, delta N T 0 z ^ 2 ∂ν.prod P) ≤ R) :
    Integrable (TV N T n) (ν.prod P) ∧
    Integrable (excess N T n) (ν.prod P) ∧
    (∫ z, excess N T n z ∂ν.prod P) =
      n*err P N ν T - 2*(T*g 0 - Upright.Growth.mean P N T 0) ∧
    Integrable (squares N T n) (ν.prod P) ∧
    (∫ z, squares N T n z ∂ν.prod P) ≤ n*R := by
  have hi (i : ℕ) (_ : i ∈ Finset.range n) := delta_int I V H T i
  have hd (i : ℕ) := delta_law I.1 V H T i
  have hi' (i : ℕ) (_ : i ∈ Finset.range n) :
      Integrable (fun z => delta N T i z ^ 2) (ν.prod P) :=
    ((hd i).comp (measurable_id.pow_const 2)).symm.integrable_snd hR.1
  have ht : Integrable (TV N T n) (ν.prod P) := integrable_finsetSum _ hi
  have hu := (data I V H T 0).2.2.2.2
  have hv := (data I V H T n).2.2.2.2
  refine ⟨ht,(ht.sub hu.1).sub hv.1,?_,integrable_finsetSum _ hi',?_⟩
  · unfold excess
    rw [integral_sub (ht.sub' hu.1) hv.1, integral_sub ht hu.1,hu.2,hv.2]
    unfold TV err
    rw [integral_finsetSum _ hi,Finset.sum_congr rfl (fun i _ => (hd i).integral_eq)]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  · unfold squares
    rw [integral_finsetSum _ hi']
    refine (Finset.sum_le_sum (fun i _ => ?_ : ∀ i ∈ Finset.range n,
      (∫ z, delta N T i z ^ 2 ∂ν.prod P) ≤ R)).trans_eq (by simp)
    exact (((hd i).comp (measurable_id.pow_const 2)).integral_eq).trans_le hR.2

lemma avg_common (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (hi : Integrable (excess N T n) (ν.prod P)) :
    ∀ᵐ ω ∂P, ∀ R, common (N ω) T n R → avg ν (excess N T n) ω ≤ 4*R := by
  have := V.attains.1
  filter_upwards [(fields I.1 H).1,hi.prod_left_ae] with ω hn he R hR
  obtain ⟨x,hx,hy⟩ := hR
  have h := (integrable_const (μ := ν) (4*R)).sub ((V.attains.2.2.2.1 x).const_mul 2)
  have hb (p : Profile ℝ) : excess N T n (p,ω) ≤ 4*R - 2*p x := by
    have hv := run_variation hn (show (0:Time) ≤ T from bot_le) p n R hx hy
    simp only [excess,TV,delta,U,Y,flatAt,Upright.field,flat_score_eq_run hn,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hv ⊢
    linarith only [hv]
  refine le_trans (integral_mono he h hb) ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) ((V.attains.2.2.2.1 x).const_mul 2),
    integral_const_mul (2:ℝ),coord_mean V]
  simp

end TetrominoDeposition.Sh.UprightScales.Compare
