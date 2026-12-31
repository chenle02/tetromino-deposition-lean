/-
Le Chen. P:sh-chord, U1: the variance, the exponential moment and the tail of the reach. Book,
Chapter 20, E:sh-chord-4 (tail with c = 1/16).
-/
module

public import TetrominoDeposition.Sh.ReachProof
public import TetrominoDeposition.Ring.PoissonMoments
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell Landing

variable {μ : Measure Mark} {s θ x : ℝ}

/-- The rate tested by exp θ. -/
def tilt (μ : Measure Mark) (θ : ℝ) : ℝ :=
  ∑ d ∈ Finset.range 4, chordJump μ (d+1) * (Real.exp (θ * ((d:ℝ)+1)) - 1)

lemma law_exp (h : 0 < chordClock μ) (hs : 0 ≤ s) (θ : ℝ) :
    ∫ k, Real.exp (θ * (k:ℝ)) ∂chordJumpLaw μ s = Real.exp (s * tilt μ θ) := by
  have p := law_power h hs (Complex.exp θ)
  have e (k : ℕ) : Complex.exp θ ^ k = ((Real.exp (θ * (k:ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.exp_natCast_mul]; push_cast; congr 1; ring
  simp only [e] at p
  rw [integral_complex_ofReal] at p
  apply Complex.ofReal_injective
  rw [p,tilt]
  push_cast
  rfl

lemma law_exp_integrable (h : 0 < chordClock μ) (hs : 0 ≤ s) (θ : ℝ) :
    Integrable (fun k : ℕ => Real.exp (θ * (k:ℝ))) (chordJumpLaw μ s) := by
  by_contra n
  exact (Real.exp_pos _).ne' ((law_exp h hs θ).symm.trans (integral_undef n))

lemma tilt_small (h : 0 < chordClock μ) (hθ : |θ| ≤ 1/4) : tilt μ θ ≤ θ + 4*θ^2 := by
  have m := mean_one h
  have b : ∀ d ∈ Finset.range 4, chordJump μ (d+1) * (Real.exp (θ * ((d:ℝ)+1)) - 1) ≤
      (θ + 4*θ^2) * (((d:ℝ)+1) * chordJump μ (d+1)) := by
    intro d hd
    have d3 : (d:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hd)
    have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have u : |θ * ((d:ℝ)+1)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by linarith : (0:ℝ) ≤ (d:ℝ)+1)]
      nlinarith [abs_nonneg θ]
    have q := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le u)).2
    have r : Real.exp (θ * ((d:ℝ)+1)) - 1 ≤ (θ + 4*θ^2) * ((d:ℝ)+1) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg θ) (by linarith : (0:ℝ) ≤ (d:ℝ)+1))
        (by linarith : (0:ℝ) ≤ 3-(d:ℝ))]
    calc _ ≤ chordJump μ (d+1) * ((θ + 4*θ^2) * ((d:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left r (jump_nonneg h _)
      _ = _ := by ring
  calc _ ≤ _ := Finset.sum_le_sum b
    _ = θ + 4*θ^2 := by rw [← Finset.mul_sum,m,mul_one]

/-- The two exponential bounds, for one tilt. -/
lemma law_chernoff (h : 0 < chordClock μ) (hs : 0 ≤ s) (h0 : 0 ≤ θ) (hθ : θ ≤ 1/4) (x : ℝ) :
    (chordJumpLaw μ s).real {k : ℕ | s + x ≤ (k:ℝ)} ≤ Real.exp (4*s*θ^2 - θ*x) ∧
    (chordJumpLaw μ s).real {k : ℕ | (k:ℝ) ≤ s - x} ≤ Real.exp (4*s*θ^2 - θ*x) := by
  have up := measure_ge_le_exp_mul_mgf (X := fun k : ℕ => (k:ℝ)) (s+x) h0
    (law_exp_integrable h hs θ)
  have dn := measure_le_le_exp_mul_mgf (X := fun k : ℕ => (k:ℝ)) (s-x) (neg_nonpos.2 h0)
    (law_exp_integrable h hs (-θ))
  have a := tilt_small h (θ := θ) (by rwa [abs_of_nonneg h0])
  have b := tilt_small h (θ := -θ) (by rwa [abs_neg,abs_of_nonneg h0])
  rw [mgf,law_exp h hs,← Real.exp_add] at up dn
  refine ⟨up.trans (Real.exp_le_exp.2 ?_),dn.trans (Real.exp_le_exp.2 ?_)⟩
  · nlinarith [mul_le_mul_of_nonneg_left a hs]
  · nlinarith [mul_le_mul_of_nonneg_left b hs]

/-- **E:sh-chord-4, the tail**, for the law of either outward reach. -/
theorem law_tail (h : 0 < chordClock μ) (hs : 0 < s) (hx : 0 < x) :
    (chordJumpLaw μ s).real {k : ℕ | x ≤ |(k:ℝ) - s|} ≤
      2 * Real.exp (-(1/16) * min (x^2/s) x) := by
  obtain ⟨θ,h0,h1,e⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1/4 ∧
      4*s*θ^2 - θ*x ≤ -(1/16) * min (x^2/s) x := by
    rcases le_total x (2*s) with c | c
    · refine ⟨x/(8*s),by positivity,by rw [div_le_iff₀ (by positivity)]; linarith,?_⟩
      have : 4*s*(x/(8*s))^2 - x/(8*s)*x = -(1/16) * (x^2/s) := by field_simp; ring
      rw [this]
      linarith [min_le_left (x^2/s) x]
    · exact ⟨1/4,by norm_num,le_rfl,by linarith [min_le_right (x^2/s) x]⟩
  obtain ⟨up,dn⟩ := law_chernoff h hs.le h0 h1 x
  have sub : {k : ℕ | x ≤ |(k:ℝ) - s|} ⊆
      {k : ℕ | s + x ≤ (k:ℝ)} ∪ {k : ℕ | (k:ℝ) ≤ s - x} := by
    intro k hk
    rcases le_abs.1 (show x ≤ |(k:ℝ) - s| from hk) with g | g
    · exact Or.inl (show s + x ≤ (k:ℝ) by linarith)
    · exact Or.inr (show (k:ℝ) ≤ s - x by linarith)
  have t := (measureReal_mono (μ := chordJumpLaw μ s) sub).trans (measureReal_union_le _ _)
  linarith [Real.exp_le_exp.2 e]

/-- **E:sh-chord-4, the variance**, for the law of either outward reach. -/
theorem law_variance (h : 0 < chordClock μ) (hs : 0 ≤ s) :
    MemLp (fun k : ℕ => (k:ℝ)) 2 (chordJumpLaw μ s) ∧
      variance (fun k : ℕ => (k:ℝ)) (chordJumpLaw μ s) ≤ 4*s := by
  let r := fun d : Fin 4 => (s * chordJump μ (d + 1)).toNNReal
  let Q := Measure.pi fun d : Fin 4 => poissonMeasure (r d)
  let X := fun (d : Fin 4) (k : Fin 4 → ℕ) => ((d.val:ℝ)+1) * (k d : ℝ)
  have l (d : Fin 4) : HasLaw (fun k : Fin 4 → ℕ => k d) (poissonMeasure (r d)) Q :=
    (measurePreserving_eval (fun d : Fin 4 => poissonMeasure (r d)) d).hasLaw
  have m (d : Fin 4) : MemLp (X d) 2 Q :=
    (Ring.poisson_memLp (measurable_pi_apply d) (l d)).const_mul _
  have i : iIndepFun X Q := iIndepFun_pi (X := fun (d : Fin 4) (n : ℕ) => ((d.val:ℝ)+1) * (n:ℝ))
    fun d => (Measurable.of_discrete).aemeasurable
  have v : variance (∑ d : Fin 4, X d) Q ≤ 4*s := by
    rw [IndepFun.variance_sum (fun d _ => m d) fun d _ e _ hde => i.indepFun hde]
    have one (d : Fin 4) : variance (X d) Q ≤ 4*s * (((d.val:ℝ)+1) * chordJump μ (d+1)) := by
      have p := Ring.poisson_variance (measurable_pi_apply d) (l d)
      have c := Real.coe_toNNReal _ (mul_nonneg hs (jump_nonneg h (d+1)))
      have d3 : (d.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
      have d0 : (0:ℝ) ≤ d.val := Nat.cast_nonneg _
      calc variance (X d) Q = ((d.val:ℝ)+1)^2 * (s * chordJump μ (d+1)) := by
            rw [variance_const_mul,p]; exact congrArg _ c
        _ ≤ _ := by
            nlinarith [mul_nonneg (mul_nonneg hs (jump_nonneg h (d+1)))
              (mul_nonneg (by linarith : (0:ℝ) ≤ (d.val:ℝ)+1) (by linarith : 0 ≤ 3-(d.val:ℝ)))]
    calc _ ≤ _ := Finset.sum_le_sum fun d _ => one d
      _ = 4*s := by
        have q := mean_one h
        rw [Finset.sum_range] at q
        rw [← Finset.mul_sum,q,mul_one]
  have e : (fun k : Fin 4 → ℕ => ((∑ d : Fin 4, (d.val+1) * k d : ℕ) : ℝ)) = ∑ d : Fin 4, X d := by
    funext k; rw [Finset.sum_apply]; push_cast; rfl
  have mm : AEMeasurable (fun k : Fin 4 → ℕ => ∑ d : Fin 4, (d.val+1) * k d) Q :=
    (Measurable.of_discrete).aemeasurable
  have mc : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) (chordJumpLaw μ s) :=
    (Measurable.of_discrete).aestronglyMeasurable
  constructor
  · refine (memLp_map_measure_iff mc mm).2 ?_
    change MemLp (fun k : Fin 4 → ℕ => ((∑ d : Fin 4, (d.val+1) * k d : ℕ) : ℝ)) 2 Q
    rw [e]
    exact memLp_finsetSum' _ fun d _ => m d
  · refine le_trans (le_of_eq ?_) v
    rw [← e]
    exact variance_map (X := fun k : ℕ => (k:ℝ)) mc.aemeasurable mm

/-- **E:sh-chord-4** for the reach of a jar. -/
theorem reach_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} (h : 0 < chordClock μ)
    (hi : Inputs μ P N B) (hs : 0 < s) (y : ℤ)
    {R : Counts → Marks → Time → ℤ → ℕ} (hR : R ∈ ({chordRight, chordLeft} : Set _)) :
    let X := fun ω => (R (N ω) (B ω) (chordTime μ s) y : ℝ)
    MemLp X 2 P ∧ ∫ ω, X ω ∂P = s ∧ variance X P ≤ 4*s ∧
      ∀ x : ℝ, 0 < x → P.real {ω | x ≤ |X ω - s|} ≤ 2 * Real.exp (-(1/16) * min (x^2/s) x) := by
  obtain ⟨law,_,mean⟩ := chordReachLaw.2 μ h _ P N B hi s hs.le y R hR
  obtain ⟨a,b⟩ := law_variance h hs.le
  have mc : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) (chordJumpLaw μ s) :=
    (Measurable.of_discrete).aestronglyMeasurable
  refine ⟨?_,mean,?_,fun x hx => ?_⟩
  · rw [← law.map_eq] at a mc
    exact (memLp_map_measure_iff mc law.aemeasurable).1 a
  · refine le_trans (le_of_eq ?_) b
    rw [← law.map_eq] at mc ⊢
    exact (variance_map (X := fun k : ℕ => (k:ℝ)) mc.aemeasurable law.aemeasurable).symm
  · have t := law_tail h hs hx
    rw [← law.map_eq,map_measureReal_apply_of_aemeasurable law.aemeasurable .of_discrete] at t
    exact t

end TetrominoDeposition.Sh.Reach
