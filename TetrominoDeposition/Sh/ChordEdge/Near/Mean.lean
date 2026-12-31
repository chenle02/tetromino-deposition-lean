/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.Near.Geometry
public import TetrominoDeposition.Sh.ChordEdge.Near.Average
public import TetrominoDeposition.Sh.ChordEdge.Near.Partner

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.Near
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- First choose the two failure budgets, then the duration fraction,
and only then the fixed relative width of the early box. -/
lemma mean (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    {v a : ℝ} (hsz : Sizes μ P N B v) (hfast : FastBoxes μ P N B v)
    (ha : 0 < a) (ha1 : a < 1) (hj : Join μ P N B v a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      let M := scale μ P N B v T r
      r*v + M - (∫ ω, chordScore μ N B r (M/r) 0 ω ∂P) ≤ ε*M := by
  let d := min (ε/10) (1/16)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd' : d ≤ 1/16 := min_le_right _ _
  have hdε : 10*d ≤ ε := by linarith [show d ≤ ε/10 from min_le_left _ _]
  let η := d^2/2
  have hη : 0 < η := by unfold η; positivity
  let b := 2/η
  have hb : 1 ≤ b := by
    rw [show b = 2/η from rfl, le_div_iff₀ hη]
    unfold η
    nlinarith
  have hclip : (1+d)/b ≤ η := by
    have hb' : 0 < b := by linarith
    rw [div_le_iff₀ hb',show b = 2/η from rfl,mul_div_cancel₀ _ hη.ne']
    linarith
  let δ := a/16
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,_,hj'⟩ := hj η hη
  obtain ⟨e,he,hed,hprice⟩ := reserve (C := C) hd
  let ρ := δ*e/24
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < 1/16 := by unfold ρ δ; nlinarith
  obtain ⟨hmax,hlim⟩ := hfast ρ d b hρ hρ' hd (by linarith) hb
  have he' : 0 < 1-e := by linarith
  have hsLimit : Tendsto (fun r : ℝ => (1-e)*r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos he').2 tendsto_id
  have htLimit : Tendsto (fun r : ℝ => e*r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos he).2 tendsto_id
  filter_upwards [eventually_ge_atTop 1, hsLimit.eventually (eventually_ge_atTop 1),
    htLimit.eventually (eventually_ge_atTop (24/δ)), htLimit.eventually hj',
    hsLimit.eventually (hlim d hd)] with r hr hs hlong hjoin hlim'
  intro T hT
  let s := (1-e)*r
  let t := e*r
  let M := scale μ P N B v T r
  let m := scale μ P N B v T s
  let L := C * scale μ P N B v T t
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := mul_pos he' hr'
  have ht' : 0 < t := mul_pos he hr'
  have hst : s+t = r := by unfold s t; ring
  have hsr : s ≤ r := by linarith
  have hsT := hsr.trans hT
  obtain ⟨_,hY,hM1,hy,_⟩ := (hsz T (hr.trans hT)).2 r ⟨hr,hT⟩
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hm : 0 < m := zero_lt_one.trans_le ((hsz T (hr.trans hT)).2 s ⟨hs,hsT⟩).2.2.1
  have hle : m ≤ M := shorter hs'.le hsr
  have hL : L ≤ d*M := by
    unfold L t
    rw [fraction he hr', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprice hM.le
  have hwide : ρ*s ≤ δ*t/24 := by
    calc ρ*s ≤ ρ*r := mul_le_mul_of_nonneg_left hsr hρ.le
         _ = δ*t/24 := by unfold ρ t; ring
  obtain ⟨z,hz,hbox⟩ := fit_box (c := 1-a/2) (by linarith) hs' ht' hρ
    (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hlong) hwide
  obtain ⟨hg,hi,hA,hbound⟩ := hmax s T hs hsT z
  obtain ⟨ha₀,hprob⟩ := hlim' T hsT z
  obtain ⟨E,hE,hp,hgood⟩ := partner hμ hc (s := s) (t := t) (L := L)
    hs' ht' hm hz hg (hprob.trans hclip)
    (fun x hx => hjoin T (by change t ≤ T; linarith) x (hbox x hx))
    hη (M/r) (div_nonneg hM.le hr'.le)
  refine le_trans (average hμ hc hr hd (by linarith) hm hle hE
    (hp.trans (by unfold η; linarith)) hi ha₀ hA hbound hY hy ?_)
    (mul_le_mul_of_nonneg_right hdε hM.le)
  filter_upwards [hgood] with ω hw
  intro hω
  have htlt := hw hω
  rw [hst] at htlt
  exact success hr' hM he hd hed (show s = (1-e)*r from rfl) hst hL v m _ _ (by rwa [hst])

end TetrominoDeposition.Sh.ChordEdge.Near
