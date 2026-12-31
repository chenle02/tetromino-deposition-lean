/-
Le Chen. P:sh-chord B2. Pay for the exchange and the ordinary reward at the tilted winner.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Favour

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

omit [IsProbabilityMeasure μ] in
/-- The scale bounds the excess and the deficit even on their common record. -/
lemma exchange_cost (hs : Sizes μ P N B v) (hr : 1 ≤ r) (hT : r ≤ T) (hε : 0 < ε) :
    let M := scale μ P N B v T r
    AtLeast P (1-ε) fun ω => X μ N B v r ω + Y μ N B v r ω ≤ (2/ε)*M := by
  let M := scale μ P N B v T r
  let Z := fun ω => X μ N B v r ω + Y μ N B v r ω
  obtain ⟨hx,hy,hM,hn,_⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hm : (∫ ω, Z ω ∂P) ≤ 2*M := by
    unfold Z
    rw [integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num))]
    have h1 := (mean_le_norm hx).trans ((le_max_left _ _).trans hn)
    have h2 := (mean_le_norm hy).trans ((le_max_right _ _).trans hn)
    linarith
  have hi : Integrable Z P := (hx.integrable (by norm_num)).add (hy.integrable (by norm_num))
  have hu := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
    add_nonneg (X_nonneg ω) (le_max_right _ _)) hi (2/ε*M)
  refine AtLeast.of_outer (S:={ω | 2/ε*M ≤ Z ω}) ?_ (ae_of_all P fun _ hw =>
    (lt_of_not_ge hw).le)
  rw [sub_sub_cancel]
  refine le_of_mul_le_mul_left ?_ (show 0 < 2/ε*M by positivity)
  exact (hu.trans hm).trans_eq (by field_simp)

omit [IsProbabilityMeasure μ] in
lemma favourable (h : Inputs μ P N B) (hf : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hε : 0 < ε)
    {s : ℝ} (hs : s = -1 ∨ s = 1) (hH : 0 < H) (hA : 0 < A) (he : H + 2*(2/ε) ≤ A*ε)
    (ho : AtLeast P η fun ω =>
      Offer (N ω) (B ω) (chordTime μ r) v (scale μ P N B v T r) r s a H) :
    let M := scale μ P N B v T r
    AtLeast P (η-ε) fun ω => (a-ε)*r ≤ s*move μ N B r (A*M/r*s) ω := by
  have hw : AtLeast P 1 fun ω => good (N ω) ∧ exactDepth (N ω) :=
    AtLeast.of_outer (S:=∅) (by simp) ((search_event h.1).mono fun _ h _ => h)
  have hM : 0 < scale μ P N B v T r := zero_lt_one.trans_le (scale_one hr)
  have hc := exchange_cost hf hr hT hε
  refine (ho.both (hc.both hw (c:=1-ε) (by linarith)) (c:=η-ε) (by linarith)).weaken
    le_rfl ?_
  rintro ω ⟨hh,hc',hn,hd⟩
  exact favour hn hd hs (zero_lt_one.trans_le hr) hM hA hH.le he hh hc'

end TetrominoDeposition.Sh.ChordEdge.Joining
