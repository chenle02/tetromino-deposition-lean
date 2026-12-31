/-
Le Chen. P:sh-chord B5. Dyadic estimates for the two split sums. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Mixed
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.UpperTail
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Halves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

lemma wider (hc : Inputs μ P N B) (hr : 1 ≤ r)
    (hx : Bound80 P (X μ N B v r) (q*M^80)) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hle : 2*a+1 ≤ C) :
    Bound80 P (cap (chordTime μ r) (r*v) ⌊a*r⌋₊ 0 ∘ recordOf N B) (C*q*M^80) := by
  refine (cap_power hc hx _).mono ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((cover_count hr ha).trans hle) (by positivity)

/-- Cover the two sets of outputs at a cost of at most 13 and 5 copies
of the half-scale moment. In either split all mixed terms cost at most q. -/
theorem pairs (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (hf : SmallFlat μ P N B v) (hd : 0 < d) (hj : Join μ P N B v d)
    (hq : 0 < q) (hq' : q ≤ 1) (hs : Budget μ P N B v q) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r+r ≤ T →
      let M := scale μ P N B v T r
      Bound80 P (topSum μ v r ∘ recordOf N B) (19*q*M^80) ∧
      Bound80 P (lowSum μ v r ∘ recordOf N B) (19*q*M^80) := by
  obtain ⟨b,η,hb,hη,hm⟩ := mixed.{w} hq hq'
  filter_upwards [eventually_ge_atTop 1,hs,upper_tail hμ hc hf hd hj hb hη,
    lower_tail hf hb hη] with r hr hs' hu hl
  intro T hT
  let M := scale μ P N B v T r
  let t := chordTime μ r
  let Q := fun n => cap t (r*v) n 0 ∘ recordOf N B
  let Z := short t (r*v) 0 ∘ recordOf N B
  have hM : 0 < M := zero_lt_one.trans_le (Boxes.scale_one hr)
  have hT' : r ≤ T := by linarith
  obtain ⟨hx,hy⟩ := hs' T hT'
  constructor
  · have hm' (n : ℕ) : Measurable (Q n) := (cap_meas _ _ _ _).comp (record_meas hc)
    have hp (n : ℕ) (ω : Ω) : 0 ≤ Q n ω := cap_pos _ _ _ _ _
    refine (hm P (Q ⌊6*r⌋₊) (Q ⌊2*r⌋₊) M (hm' _) (hm' _) hM (hp _) (hp _)
      ?_ ?_ (hu T hT)).law (top_law hc v r).symm
    · exact wider hc hr hx hq.le (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
    · exact wider hc hr hx hq.le (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  · have hz : Measurable Z := (short_meas _ _ _).comp (record_meas hc)
    have hp (ω : Ω) : 0 ≤ Z ω := le_max_right _ _
    have ht := short_law hc v r
    have hw : Bound80 P Z (q*M^80) := hy.law ht.symm
    refine (hm P Z Z M hz hz hM hp hp (hw.mono ?_) (hw.mono ?_)
      ((tail_eq ht (b*M)).trans_le (hl T hT'))).law (low_law hc v r).symm
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
