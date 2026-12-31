/-
Le Chen. P:sh-chord B5. From a uniform moment bound to a strictly smaller one. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Split
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Pairs
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Exceptional

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma add_exception {Z W : Ω → ℝ} {E : Set Ω} (he : MeasurableSet E)
    (hz : MemLp Z 80 P) (hw : Bound80 P W A) (hp : ∀ ω, 0 ≤ Z ω)
    (hle : ∀ᵐ ω ∂P, ω ∉ E → Z ω ≤ W ω)
    (hc : (∫ ω, E.indicator (fun z => Z z ^ 80) ω ∂P) ≤ q) :
    Bound80 P Z (A+q) := by
  have hi := (power_eq hz).1
  have hj := hi.indicator he
  refine ⟨hi,le_trans (integral_mono_ae hi (hw.1.add hj) ?_) ?_⟩
  · filter_upwards [hle] with ω h
    rw [Pi.add_apply]
    by_cases hx : ω ∈ E
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_left (by positivity)
    · rw [indicator_of_notMem hx,add_zero]
      exact pow_le_pow_left₀ (hp ω) (h hx) _
  simp only [Pi.add_apply]
  rw [integral_add hw.1 hj]
  exact add_le_add hw.2 hc

omit [IsProbabilityMeasure μ] in
lemma double_bound (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r+r ≤ T) (hq : 0 < q)
    (hu : Bound80 P (topSum μ v r ∘ recordOf N B) (19*q*scale μ P N B v T r^80))
    (hl : Bound80 P (lowSum μ v r ∘ recordOf N B) (19*q*scale μ P N B v T r^80))
    {E : Set Ω} (he : MeasurableSet E) (hE : remote μ N B (r+r) ⊆ E)
    (hi : (∫ ω, E.indicator (fun z => X μ N B v (r+r) z ^ 80) ω ∂P) ≤ q) :
    let M := scale μ P N B v T (r+r)
    Bound80 P (X μ N B v (r+r)) (3/4*q*M^80) ∧
      Bound80 P (Y μ N B v (r+r)) (3/4*q*M^80) := by
  let M := scale μ P N B v T r
  have hr' : 1 ≤ r+r := by linarith
  have hr0 := zero_le_one.trans hr
  obtain ⟨hx,hy,_⟩ := (hs T (hr'.trans hT)).2 (r+r) ⟨hr',hT⟩
  have hub : ∀ᵐ ω ∂P, ω ∉ E → X μ N B v (r+r) ω ≤
      (topSum μ v r ∘ recordOf N B) ω :=
    (top_le hμ hc hr0 v).mono fun _ h hw => h (mt (@hE _) hw)
  have huc := add_exception he hx hu (fun _ => Boxes.X_nonneg _) hub hi
  have hlc : Bound80 P (Y μ N B v (r+r)) (19*q*M^80) := by
    have hiy := (power_eq hy).1
    refine ⟨hiy,(integral_mono_ae hiy hl.1 ?_).trans hl.2⟩
    filter_upwards [low_le hμ hc hr0 v] with ω hw
    exact pow_le_pow_left₀ (le_max_right _ _) hw _
  have hk : q ≤ q*M^80 := le_mul_of_one_le_right hq.le
    (one_le_pow₀ (Boxes.scale_one hr))
  have hh : 19*q*M^80+q ≤ 3/4*q*scale μ P N B v T (r+r)^80 := by
    rw [scale_double hr0]
    change 19*q*M^80+q ≤ 3/4*q*(32*M^80)
    linarith only [hk,hq]
  exact ⟨huc.mono hh,hlc.mono (le_trans (le_add_of_nonneg_right hq.le) hh)⟩

/-- D. One step uses 19q for the two independent terms including their mixed powers and at most q
more on the exceptional event. The 80th power of the scale increases by a factor of 32. -/
theorem contract (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hf : SmallFlat μ P N B v) (hd : 0 < d) (hj : Join μ P N B v d)
    (hq : 0 < q) (hq' : q ≤ 1) (hb : Budget μ P N B v q) :
    Budget μ P N B v (3/4*q) := by
  have ht : Tendsto (fun r : ℝ => r/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hm := pairs hμ hc hf hd hj hq hq' hb
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually hm,
    exceptional hμ hc hs hq] with r hr hu he
  intro T hT
  obtain ⟨E,hE,hE',hi⟩ := he
  have h : r/2+r/2 = r := by ring
  obtain ⟨ht,hl⟩ := hu T (h.trans_le hT)
  have he' : remote μ N B (r/2+r/2) ⊆ E := by rw [h]; exact hE'
  have hc' := double_bound hμ hc hs hr (h.trans_le hT) hq ht hl hE he' (by rw [h]; exact hi)
  rw [h] at hc'
  exact hc'

end TetrominoDeposition.Sh.ChordEdge.FullMoment
