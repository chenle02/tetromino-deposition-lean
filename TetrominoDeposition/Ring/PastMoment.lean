/-
Le Chen. Reversal of finite launch words and Fatou's lemma for the stationary law. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PastProfile
public import TetrominoDeposition.Ring.WidthContraction
public import Mathlib.Data.List.FinRange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma rev_ofFn {E : Type} {n : ℕ} (f : Fin n → E) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,List.map_map]

lemma past_moment (ha : Admissible L μ) (hp : 0 < interactionMass μ) (n : ℕ) :
    Integrable (fun z => halfRange (fromPast n z)^2) (streamLaw L μ) ∧
    (∫ z, halfRange (fromPast n z)^2 ∂streamLaw L μ) ≤ rangeBound L μ := by
  have h := stream_iid L μ
  let V := fun (z : Stream L) (i : Fin n) => z i.rev.val
  have hv : HasLaw V (wordLaw L μ n) (streamLaw L μ) :=
    (h.2.1.precomp (g := fun i : Fin n => i.rev.val)
      (Fin.val_injective.comp Fin.rev_injective)).hasLaw_pi fun i => h.2.2 i.rev.val
  let F := fun u : Fin n → Letter L => halfRange (run (List.ofFn u) 0)^2
  have hf : Integrable F (wordLaw L μ n) := Integrable.of_finite
  have eq : (fun z : Stream L => halfRange (fromPast n z)^2) = F ∘ V := by
    funext z
    rw [fromPast,halfRange_relative,prefix_list,rev_ofFn]
    rfl
  rw [eq,hv.integral_comp hf.aestronglyMeasurable]
  exact ⟨hv.integrable_comp hf, count_range ha hp h n⟩

lemma past_spread (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    {H : Stream L → Surface L} (hm : Measurable H)
    (he : ∀ᵐ z ∂streamLaw L μ, ∀ᶠ n in atTop, fromPast n z = H z) :
    Spread μ ((streamLaw L μ).map H) id := by
  let Q := streamLaw L μ
  let f := fun h : Surface L => halfRange h ^ 2
  let F := fun n z => ENNReal.ofReal (f (fromPast n z))
  have mf : Measurable f := measurable_halfRange.pow_const 2
  have mf' (n : ℕ) : Measurable (F n) := (mf.comp (fromPast_meas n)).ennreal_ofReal
  have hl : (∫⁻ h, ENNReal.ofReal (f h) ∂Q.map H) ≤ ENNReal.ofReal (rangeBound L μ) := by
    rw [lintegral_map mf.ennreal_ofReal hm]
    have eq : (fun z => ENNReal.ofReal (f (H z))) =ᵐ[Q]
        fun z => liminf (fun n => F n z) atTop := by
      filter_upwards [he] with z hz
      have eq' : (fun n => F n z) =ᶠ[atTop] fun _ => ENNReal.ofReal (f (H z)) :=
        hz.mono fun n hn => by simp only [F,hn]
      exact ((tendsto_const_nhds.congr' eq'.symm).liminf_eq).symm
    rw [lintegral_congr_ae eq]
    refine (lintegral_liminf_le mf').trans (liminf_le_of_frequently_le'
      (Eventually.frequently (Eventually.of_forall fun n => ?_)))
    obtain ⟨hi,hb⟩ := past_moment ha hp n
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => sq_nonneg _)).symm.trans_le (ENNReal.ofReal_le_ofReal hb)
  have hn : 0 ≤ᵐ[Q.map H] f := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable f (Q.map H) :=
    ⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine spread_of_bound measurable_id hi ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hl
  have hb : 0 ≤ rangeBound L μ := by unfold rangeBound; positivity
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hl

end TetrominoDeposition.Ring
