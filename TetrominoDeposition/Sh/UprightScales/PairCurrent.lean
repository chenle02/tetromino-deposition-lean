/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Expected shortfall of the stationary
current. Book, Chapter 20. Adapted from Sh/Scales/PairCurrent.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairVariation
public import TetrominoDeposition.Sh.UprightScales.PairCutoff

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

variable {K : ℝ}

def loss (N : Ω → Counts) (T : Time) (v : ℝ) (z : Profile ℝ × Ω) :=
  max (T*v - Y N T 0 z) 0

lemma conditional_loss (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (hK : 0 < K) (hp : ∀ n : ℤ, ∫ p, |p n| ∂ν ≤ K*(B+|(n:ℝ)| * h))
    (hB : 0 < B) (hz : 1 ≤ z) (hi : Integrable (loss N T v) (ν.prod P)) :
    ∀ᵐ ω ∂P, ¬Upright.Scale.Excess (N ω) T {0} v B h z →
      (T:ℝ)*v - Upright.field N T 0 0 ω ≤ z*B →
      avg ν (loss N T v) ω ≤ z*((1+5*K)*B) := by
  have := V.attains.1
  have ht : (0:Time) ≤ T := bot_le
  filter_upwards [(fields I.1 H).1,hi.prod_left_ae] with ω hn hj hu hl
  obtain ⟨x,q,hq,he⟩ := (run_best (3/4) full hn ht 0 0).2
  rw [Pi.zero_apply,zero_add] at he
  simp only [Upright.field,flat_score_eq_run hn,he] at hl
  have hs : q - T*v + h/2 * |(x:ℝ)| ≤ z*B := by
    refine le_of_not_gt fun hx => hu ⟨T,le_rfl,0,rfl,x,q,by rwa [tsub_self],?_⟩
    simpa using hx
  have hx : B+|(x:ℝ)| * h ≤ 5*z*B := by
    linarith only [hl,hs,mul_le_mul_of_nonneg_right hz hB.le]
  have h₁ := (V.attains.2.2.2.1 x).abs
  have h₂ := (integrable_const (z*B)).add h₁
  refine (integral_mono hj h₂ ?_).trans ?_
  · intro p
    simp only [Pi.add_apply,loss,Y]
    have hf := (run_best (3/4) full hn ht p 0).1 x q hq
    exact max_le (by linarith only [hf,hl,neg_le_abs (p x)])
      (add_nonneg (mul_nonneg (zero_le_one.trans hz) hB.le) (abs_nonneg _))
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h₁,integral_const,probReal_univ,one_smul]
  linarith only [hp x,mul_le_mul_of_nonneg_left hx hK.le]

lemma current (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (hK : 0 < K) (hp : ∀ n : ℤ, ∫ p, |p n| ∂ν ≤ K*(B+|(n:ℝ)| * h))
    (hB : 0 < B) (hh : 0 < h) (hc : 0 < c) (ht : Tails.{u} (g 0) T B h C c) :
    (∫ z, |Y N T 0 z - T*g 0| ∂ν.prod P) ≤
      (2 * |tailFactor c (2*C) 1| * (1+5*K))*B := by
  have := V.attains.1
  obtain ⟨_,_,hi,he,_⟩ := data I V H T 0
  have hj : Integrable (loss N T (g 0)) (ν.prod P) :=
    ((integrable_const _).sub hi).sup (integrable_const _)
  have hs : Integrable (avg ν (loss N T (g 0))) P := hj.integral_prod_right
  have hl := (tail_one (C := 2*C) hs.aemeasurable
    (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _) hc
    (show 0 < (1+5*K)*B by positivity) (by
      intro z hz
      have h₁ := (ht Ω P N H z hz).1 {0} (by
        rintro i rfl j rfl
        simpa using (div_pos hB hh).le)
      have h₂ := (ht Ω P N H z hz).2 T le_rfl
      refine le_trans (mono_ae ?_) ((measureReal_union_le _ _).trans
        ((add_le_add h₁ h₂).trans_eq (by ring)))
      filter_upwards [conditional_loss I V H hK hp hB hz hj] with ω hω hx
      exact or_iff_not_imp_left.mpr fun hu => lt_of_not_ge fun hu' =>
        not_lt_of_ge (hω hu hu') hx)).2
  rw [avg_eq hj] at hl
  have hi' := hi.sub' (integrable_const ((T:ℝ)*g 0))
  have hv : (∫ z, |Y N T 0 z - T*g 0| ∂ν.prod P) =
      ∫ z, (Y N T 0 z - T*g 0) + 2*loss N T (g 0) z ∂ν.prod P := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hx : 0 ≤ Y N T 0 z - T*g 0
    · rw [abs_of_nonneg hx,loss,max_eq_right (by linarith only [hx])]; ring
    rw [abs_of_neg (lt_of_not_ge hx),loss,max_eq_left (by linarith only [hx])]
    ring
  rw [hv,integral_add hi' (hj.const_mul _),integral_const_mul,
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,he]
  linarith only [hl]

end TetrominoDeposition.Sh.UprightScales.Compare
