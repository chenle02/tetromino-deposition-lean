/-
Le Chen. L:jar-meeting, Chapter 13. Conditioning on rejected counts leaves independent full marks
and bits.
-/
module

public import TetrominoDeposition.Cell.ConditionalGaps
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.CombineLaws
public import TetrominoDeposition.EveryJar.RepeatTarget
public import TetrominoDeposition.EveryJar.FrequentTimeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time} {O : JarHistory}
  {l : List (Key × ℤ)} {n : Counts}

def letter (B : Ω → Marks) (z : Key) (p : Ω × Bits) : Mark × Bool := (B p.1 z, p.2 z)

def factor (g : Mark) (v : Mark × Bool) : ℝ :=
  if v.1 = g ∧ v.2 = true then Real.exp (-1) else 1

def base (μ : Measure Mark) (δ : unitInterval) (g : Mark) : ℝ :=
  if 1/8192 ≤ μ.real {g} then 1 - (δ:ℝ) / 16384 else 1

lemma base_bounds (μ : Measure Mark) (δ : unitInterval) (g : Mark) :
    base μ δ g ∈ Icc (0:ℝ) 1 := by
  unfold base
  split <;> constructor <;> linarith [δ.2.1, δ.2.2]

lemma factor_bound (h : Inputs μ P N B) (δ : unitInterval) (g : Mark) (z : Key) :
    (∫ p, factor g (letter B z p) ∂P.prod (coinLaw δ)) ≤ base μ δ g := by
  have hm : MeasurePreserving (fun ω => B ω z) P μ :=
    ⟨h.2.1.eval, (h.2.2.2.2 z).map_eq⟩
  have e := (hm.prod (coin_eval δ z)).hasLaw.integral_comp
    (measurable_of_countable (factor g)).aestronglyMeasurable
  refine e.trans_le ?_
  rw [integral_prod _ Integrable.of_finite]
  have aux (x : Mark) :
      (∫ b, factor g (x,b) ∂bernoulliMeasure true false δ) =
        1 - ({g} : Set Mark).indicator (fun _ => (1-Real.exp (-1)) * (δ:ℝ)) x := by
    rw [integral_bernoulliMeasure]
    by_cases he : x = g <;> simp [factor, he, Set.indicator, smul_eq_mul]
    ring
  simp_rw [aux]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator
    (measurableSet_singleton g)), integral_const, probReal_univ, one_smul,
    integral_indicator_const _ (measurableSet_singleton g), smul_eq_mul]
  have hδ := δ.2.1
  have hμ : 0 ≤ μ.real {g} := measureReal_nonneg
  have hx : 1/2 ≤ 1 - Real.exp (-1) := by linarith [exp_minus_one]
  unfold base
  split
  · rename_i hg
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hg hx (by norm_num) hμ) hδ]
  · exact sub_le_self _ (mul_nonneg hμ (mul_nonneg (by linarith) hδ))

lemma marked_product (h : Inputs μ P N B) (δ : unitInterval) (O : JarHistory)
    (s : Finset Ticket) (hi : InjOn Prod.fst (s : Set Ticket)) :
    (∫ p, ∏ q ∈ s, factor (O.2 q.2) (letter B q.1 p) ∂P.prod (coinLaw δ)) ≤
      ∏ q ∈ s, base μ δ (O.2 q.2) := by
  let Q := P.prod (coinLaw δ)
  have h₁ : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd Q (coinLaw δ) := measurePreserving_snd
  have ind : iIndepFun (letter B) Q :=
    join_rows (h.2.1.comp measurable_fst) measurable_snd
      (pull_indep h₁ (fun _ => h.2.1.eval) h.2.2.2.1)
      (pull_indep h₂ (fun i => measurable_pi_apply i) (coin_iid δ))
      (indepFun_prod h.2.1 measurable_id)
  have hm (z : Key) : Measurable (letter B z) :=
    (h.2.1.eval.comp measurable_fst).prodMk measurable_snd.eval
  have hi' : Injective (fun q : s => q.val.1) :=
    fun a b he => Subtype.ext (hi a.property b.property he)
  have e := (ind.precomp hi').integral_fun_prod_comp
    (f:=fun q : s => factor (O.2 q.val.2)) (fun _ => (hm _).aemeasurable)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
  refine le_trans (b := ∫ p, ∏ q : s, factor (O.2 q.val.2) (letter B q.val.1 p) ∂Q)
    (le_of_eq ?_) (e.trans_le ?_)
  · apply integral_congr_ae
    filter_upwards with p
    exact (Finset.prod_coe_sort (f := fun q : Ticket => factor (O.2 q.2) (letter B q.1 p))
      (s := s)).symm
  · rw [← Finset.prod_coe_sort (s := s) (f := fun q : Ticket => base μ δ (O.2 q.2))]
    refine Finset.prod_le_prod₀ ?_ (fun _ _ => factor_bound h δ _ _)
    intro q _
    apply integral_nonneg
    intro p
    simp only [Pi.zero_apply, factor]
    split
    · exact (Real.exp_pos _).le
    · exact zero_le_one

end TetrominoDeposition.EveryJar.Meeting
