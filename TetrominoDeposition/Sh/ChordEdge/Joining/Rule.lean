/-
Le Chen. P:sh-chord B2. Uniform expected displacement and loss for one tilted rule. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Cost
public import TetrominoDeposition.Sh.ChordEdge.Joining.Mean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Boxes

def strength (H ε : ℝ) := (H + 2 * (2/ε)) / ε

def price (H ε : ℝ) := 10 + 4 * strength H ε

lemma price_ge (hH : 0 < H) (hε : 0 < ε) : 10 ≤ price H ε := by
  unfold price strength
  exact le_add_of_nonneg_right (by positivity)

variable {s : ℝ}

/-- A single output-centred measurable winner replaces the two cases of
selection followed by fallback. The expected surcharge is paid at all outcomes. -/
theorem rule (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hf : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hε : 0 < ε) (hs : s = -1 ∨ s = 1)
    (hH : 0 < H) (ha : -1 ≤ a-ε) (hC : price H ε ≤ C)
    (ho : AtLeast P η fun ω =>
      Offer (N ω) (B ω) (chordTime μ r) v (scale μ P N B v T r) r s a H)
    {condition : ℝ → Prop} (hc : ∀ x : ℝ,
      (-1 + (a-ε+1)*(η-ε))*r - 4*Real.sqrt r ≤ s*x → condition x) :
    Choice μ P N B v (scale μ P N B v T r) r C condition := by
  let M := scale μ P N B v T r
  let A := strength H ε
  let u := A*M/r*s
  let R := radius μ N B r chordRight
  let L := radius μ N B r chordLeft
  have hR : Radius P r R := radius_bounds hμ h hr (.inl rfl)
  have hL : Radius P r L := radius_bounds hμ h hr (.inr rfl)
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have hA : 0 < A := by unfold A strength; positivity
  have he : H + 2*(2/ε) ≤ A*ε := le_of_eq (div_mul_cancel₀ _ hε.ne').symm
  have hz := (distrib h r u 0).aemeasurable_snd
  have hm : AEStronglyMeasurable (move μ N B r u) P :=
    ((measurable_of_countable (fun z : ℤ × ℤ => (z.1:ℝ))).comp_aemeasurable
      hz).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂P, -L ω ≤ move μ N B r u ω ∧ move μ N B r u ω ≤ R ω := by
    filter_upwards [search_event h.1] with ω hw
    exact within hw.1 (win_spec hw.1 hw.2 B μ r u).1
  obtain ⟨hi,hj,hk⟩ := square hR hL hm hb
  have hr0 := zero_lt_one.trans_le hr
  have hmean := drift hR hL hi hb hs hr0 ha (favourable h hf hr hT hε hs hH hA he ho)
  have hlu : AEStronglyMeasurable (loss μ N B v r u) P :=
    ((measurable_of_countable (fun z : ℤ × ℤ => max (r*v-z.2) 0)).comp_aemeasurable
      hz).aestronglyMeasurable
  obtain ⟨_,hy,_,hn,_⟩ := (hf T (hr.trans hT)).2 r ⟨hr,hT⟩
  have hy' : (∫ ω, Y μ N B v r ω ∂P) ≤ M :=
    (mean_le_norm hy).trans ((le_max_right _ _).trans hn)
  have hcost : ∀ᵐ ω ∂P, ‖loss μ N B v r u ω‖ ≤
      Y μ N B v r ω + (2*A*M/r) * (R ω + L ω) := by
    filter_upwards [search_event h.1] with ω hw
    exact win_cost hw.1 hw.2 hs hr0 hM hA v
  obtain ⟨hi',he'⟩ := cheap hR hL (hy.integrable (by norm_num)) hy' hlu hcost hr0
  refine choice h hi hj hi' (hc _ hmean) (hk.trans ?_) (he'.trans ?_)
  · exact mul_le_mul_of_nonneg_right ((price_ge hH hε).trans hC) (sq_nonneg _)
  · have hh : 10 + 4*A ≤ C := hC
    exact mul_le_mul_of_nonneg_right (by linarith) hM.le

end TetrominoDeposition.Sh.ChordEdge.Joining
