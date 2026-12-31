/-
Le Chen. P:sh-chord B5. The mixed powers of two independent half-interval bounds. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Powers
public import TetrominoDeposition.Cell.Edge.MomentSum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

lemma independent_terms {S w : Ω → ℝ} (hS : Measurable S) (hw : Measurable w)
    (h₀ : ∀ ω, 0 ≤ S ω) (h₁ : ∀ ω, 0 ≤ w ω) (hs : Bound80 P S (13*q))
    (ht : Bound80 P w (5*q)) (hd : 0 ≤ δ)
    (he : ∀ k : ℕ, 1 ≤ k → k < 80 → (∫ ω, w ω ^ k ∂P) ≤ δ) :
    Bound80 (P.prod P) (fun z => S z.1 + w z.2) (13*q + 5*q + 2^80 * δ * (1 + 13*q)) := by
  let f := fun z : Ω × Ω => S z.1
  let g := fun z : Ω × Ω => w z.2
  have hf : Measurable f := hS.comp measurable_fst
  have hg : Measurable g := hw.comp measurable_snd
  have hf₀ : ∀ z, 0 ≤ f z := fun _ => h₀ _
  have hg₀ : ∀ z, 0 ≤ g z := fun _ => h₁ _
  have hif : Integrable (fun z => f z ^ 80) (P.prod P) :=
    measurePreserving_fst.integrable_comp_of_integrable (g := fun z => S z ^ 80) hs.1
  have hig : Integrable (fun z => g z ^ 80) (P.prod P) :=
    measurePreserving_snd.integrable_comp_of_integrable (g := fun z => w z ^ 80) ht.1
  have eqf (k : ℕ) : (∫ z, f z ^ k ∂P.prod P) = ∫ ω, S ω ^ k ∂P := by
    simpa only [probReal_univ,one_smul] using
      (integral_fun_fst (μ := P) (ν := P) (fun ω => S ω ^ k))
  have eqg (k : ℕ) : (∫ z, g z ^ k ∂P.prod P) = ∫ ω, w ω ^ k ∂P := by
    simpa only [probReal_univ,one_smul] using
      (integral_fun_snd (μ := P) (ν := P) (fun ω => w ω ^ k))
  have hm (k : ℕ) (_ : k ≤ 80) :
      (∫ z, f z ^ (80-k) * g z ^ k ∂P.prod P) =
        (∫ z, f z ^ (80-k) ∂P.prod P) * ∫ z, g z ^ k ∂P.prod P := by
    rw [eqf,eqg]
    exact integral_prod_mul (fun ω => S ω ^ (80-k)) (fun ω => w ω ^ k)
  have hle := Edge.binom_bound hf₀ hg₀ hf hg (by norm_num : 1 ≤ 80) hif hig hm hd
    ((eqg 80).trans_le ht.2) (fun k hk hk' => (eqg k).trans_le (he k hk hk'))
  refine ⟨Edge.int_add_pow hf₀ hg₀ hf hg hif hig,hle.trans ?_⟩
  rw [eqf]
  gcongr <;> exact hs.2

universe u

/-- D. Smallness of lower moments is only needed for one summand. -/
theorem mixed (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ b η : ℝ, 0 < b ∧ 0 < η ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S w : Ω → ℝ) (M : ℝ), Measurable S → Measurable w → 0 < M →
      (∀ ω, 0 ≤ S ω) → (∀ ω, 0 ≤ w ω) →
      Bound80 P S (13*q*M^80) → Bound80 P w (5*q*M^80) →
      P.real {ω | b*M ≤ w ω} ≤ η →
      Bound80 (P.prod P) (fun z => S z.1 + w z.2) (19*q*M^80) := by
  let δ := q/(2^80*14)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b,η,hb,hη,ht⟩ := Edge.lower_small.{u} 80 (by norm_num : (0:ℝ) ≤ 5) hd
  refine ⟨b,η,hb,hη,?_⟩
  intro Ω _ P _ S w M hS hw hM h₀ h₁ hs hw' htail
  have hh := hw'.div hM
  have hle : 5*q ≤ 5 := by linarith
  have he := ht P (fun ω => w ω / M) (fun ω => div_nonneg (h₁ ω) hM.le) (hw.div_const M)
    hh.1 (hh.2.trans hle) (by simpa only [le_div_iff₀ hM] using htail)
  have hi := independent_terms (hS.div_const M) (hw.div_const M)
    (fun ω => div_nonneg (h₀ ω) hM.le) (fun ω => div_nonneg (h₁ ω) hM.le)
    (hs.div hM) hh hd.le he
  have hc : 2^80 * δ * (1 + 13*q) ≤ q := by
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith : 1+13*q ≤ 14)
      (show 0 ≤ (2:ℝ)^80*δ by positivity)) ?_
    unfold δ
    exact le_of_eq (by ring)
  have hx := hi.mono (by linarith only [hc] :
    13*q + 5*q + 2^80 * δ * (1 + 13*q) ≤ 19*q)
  simp only [Bound80,← add_div,div_pow,integral_div] at hx
  refine ⟨?_,(div_le_iff₀ (by positivity : 0 < M^80)).mp hx.2⟩
  refine (hx.1.mul_const (M^80)).congr ?_
  exact ae_of_all _ fun _ => div_mul_cancel₀ _ (pow_ne_zero 80 hM.ne')

end TetrominoDeposition.Sh.ChordEdge.FullMoment
