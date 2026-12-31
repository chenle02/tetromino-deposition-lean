/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Noise
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

variable {r M v ε τ : ℝ} {χ : Counts × Marks → ℤ × ℤ}

/- Normalize the two increments. Translation gives both zero means
even if the cones overlap. -/
omit [IsProbabilityMeasure μ] in
lemma increments (hc : Inputs μ P N B) (hr : 0 < r) (hM : 0 < M)
    (hw : NearAt μ P N B v M r τ χ) (i j : ℤ)
    (hq : ∀ k,
      let f := fun ω => chordScore μ N B r 0 k ω - r*v
      MemLp f 4 P ∧ (∫ ω, (f ω)^4 ∂P) ≤ 2*M^4)
    (hl : (ε*M)^2 ≤ (∫ ω, (chordScore μ N B r 0 j ω - chordScore μ N B r 0 i ω)^2 ∂P) +
      (τ*M)^2) :
    Moves P (fun ω => (chordScore μ N B r 0 j ω - chordScore μ N B r 0 i ω)/M)
      (fun ω => (prize μ N B χ r j ω - prize μ N B χ r i ω)/M)
      (fun ω => ((offset μ N B χ r j ω : ℝ) - offset μ N B χ r i ω)/r) ε τ := by
  let F := chordScore μ N B r 0
  let Q := prize μ N B χ r
  let Z := fun k ω => (offset μ N B χ r k ω : ℝ)
  obtain ⟨_,iq,iz,iu,ix,_,ihu,ihx⟩ := hw.2 i
  obtain ⟨_,jq,jz,ju,jx,_,jhu,jhx⟩ := hw.2 j
  have hn := read_same hc hw.1 (chordTime μ r) j i
  have hnq : IdentDistrib (Q j) (Q i) P P :=
    hn.comp (measurable_of_countable (fun q : ℤ × ℤ => (q.2:ℝ)))
  have hnz : IdentDistrib (Z j) (Z i) P P :=
    hn.comp (measurable_of_countable (fun q : ℤ × ℤ => (q.1:ℝ)))
  obtain ⟨ci,cz⟩ := mean_gap hnq jq iq M
  obtain ⟨hi,hz⟩ := mean_gap hnz jz iz r
  have hqj : MemLp (fun ω => F j ω - r*v) 4 P := (hq j).1
  have hqi : MemLp (fun ω => F i ω - r*v) 4 P := (hq i).1
  have fm (k : ℤ) : AEStronglyMeasurable (F k) P :=
    (Cell.same_score hc .output 0 (chordTime μ r) k).aemeasurable_fst.aestronglyMeasurable
  have h₁ := noise (X := fun ω => Z j ω-r) (Y := fun ω => Z i ω-r)
    hr jx ix (jz.aestronglyMeasurable.sub aestronglyMeasurable_const)
    (iz.aestronglyMeasurable.sub aestronglyMeasurable_const) jhx ihx
  have h₂ := noise (X := fun ω => F i ω-Q i ω) (Y := fun ω => F j ω-Q j ω)
    hM iu ju ((fm i).sub iq.aestronglyMeasurable) ((fm j).sub jq.aestronglyMeasurable) ihu jhu
  have h₃ := quartic hM hqj hqi (hq j).2 (hq i).2
  have h₂' (ω : Ω) : (F i ω-Q i ω-(F j ω-Q j ω))/M =
      (Q j ω-Q i ω)/M - (F j ω-F i ω)/M := by ring
  simp only [sub_sub_sub_cancel_right] at h₁ h₃
  simp only [h₂'] at h₂
  refine ⟨ci,hi,cz,hz,h₃.1,h₂.1,h₃.2.1,h₁.1,?_,h₂.2,h₃.2.2,h₁.2⟩
  simp only [div_pow,integral_div]
  rw [le_div_iff₀ (by positivity : 0 < M^2)]
  linarith only [hl]

/- The tilted rule is a competitor at tilt zero after dropping its
tilt reward. Its near-optimal mean therefore also controls the bias. -/
omit [IsProbabilityMeasure μ] in
lemma bias (hc : Inputs μ P N B) (hw : NearAt μ P N B v M r τ χ) :
    r*v - (∫ ω, chordScore μ N B r 0 0 ω ∂P) ≤ τ*M := by
  obtain ⟨hh,hi,_,_,_,he,_⟩ := hw.2 0
  refine le_trans (sub_le_sub_left (integral_mono_ae hi
    (show Integrable (chordScore μ N B r 0 0) P from
      (Cell.lineScore_mean hc 0 (Cell.initialWindow (chordTime μ r)) .output 0).1) ?_) _) he.2
  filter_upwards [hh,Cell.search_event hc.1] with ω hw' hω
  let p := readChoice χ (chordTime μ r) 0 N B ω
  have hp : p ∈ Cell.choices (N ω) (B ω) 0 (Cell.initialWindow (chordTime μ r)) .output := hw'.1
  have h := Cell.score_is_max (b := B ω) (z := 0) (w := Cell.initialWindow (chordTime μ r))
    (side := .output) (u := 0) hω.1 hω.2
  change (p.2:ℝ) ≤ Cell.lineScore (N ω) (B ω) 0 (Cell.initialWindow (chordTime μ r)) .output 0
  simpa [Cell.pay] using h.2 (mem_image_of_mem _ hp)

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
