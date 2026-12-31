/-
Le Chen. P:sh-chord A3, Chapter 20. A leaf has length at most two. Bound its change in
relative position by 2 |ν|, using the available strip width J to absorb that displacement.
Adapted from Cell/SpatialTest, LeafPay, DyadicFailure and DyadicTotal.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Control

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {m : Marks}

lemma relative_end_jar (hd : 2*|ν| ≤ J) (hs : (s:ℝ) ≤ 2) (hu : l ∈ Icc t (t+s))
    (hp : |relativeSite d ν l y| ≤ Z) : |relativeSite d ν (t+s) y| ≤ Z+J := by
  have h₁ : (t:ℝ) ≤ l := hu.1
  have h₂ : (l:ℝ) ≤ t+s := by simpa using (show (l:ℝ) ≤ ((t+s:Time):ℝ) from hu.2)
  have h₃ : |ν*((t:ℝ)+s-l)| ≤ J := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₂)]
    linarith only [hd,mul_le_mul_of_nonneg_left (by linarith only [hs,h₁] :
      (t:ℝ)+s-l ≤ 2) (abs_nonneg ν)]
  rw [show relativeSite d ν (t+s) y = relativeSite d ν l y+ν*((t:ℝ)+s-l)
    by unfold relativeSite; rw [NNReal.coe_add]; ring]
  exact (abs_add_le _ _).trans (add_le_add hp h₃)

lemma shifted_cost_jar (hJ : 2 ≤ J) (hz : 0 ≤ Z) (he : 0 ≤ e) :
    0 ≤ e*(1+Z/J) ∧ e*(1+(Z+J)/J) ≤ 2*(e*(1+Z/J)) := by
  have hp : 0 < J := by linarith
  have h₁ := div_nonneg hz hp.le
  have h₂ := (div_le_one hp).mpr (le_refl J)
  rw [add_div Z]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h₂ he,mul_nonneg he h₁]⟩

lemma test_leaf_jar (hn : good n) (hd : exactDepth n) (hν : 2*|ν| ≤ J)
    (hs : (s:ℝ) ≤ 2) (hv : v w ≤ e) (he : 0 ≤ e)
    (hJ : 2 ≤ J) (hz : 0 ≤ Z) (ht : spatialTest n m v d ν J w e t s) :
    SlicePay n m v d ν Z w (e*(1+Z/J)) t (t+s) := by
  obtain ⟨h₁,h₂⟩ := shifted_cost_jar hJ hz he
  have hp : 0 < J := by linarith
  have h₃ : e ≤ e*(1+Z/J) :=
    le_mul_of_one_le_right he (le_add_of_nonneg_right (div_nonneg hz hp.le))
  have hi (u l) (hu : t ≤ u) (hul : u ≤ l) (hl : l ≤ t+s) :
      segmentPay n m v d ν Z w (2048*(e*(1+Z/J))) u l := by
    intro x y k hk hm
    have h₄ := relative_end_jar hν hs ⟨hu.trans hul,hl⟩ (hm _ (last_mem hul hk d ν))
    have h₅ := (extended_pay hn hd hu hul hl hk w).trans (ht _ (by linarith) y h₄)
    have h₆ : (l:ℝ) ≤ t+s := by simpa using (show (l:ℝ) ≤ ((t+s:Time):ℝ) from hl)
    have h₇ : 0 ≤ (s:ℝ)-((l:ℝ)-u) := by linarith only [h₆,show (t:ℝ) ≤ u from hu]
    have h₈ : (s:ℝ)-((l:ℝ)-u) ≤ 2 := by linarith only [hs,show (u:ℝ) ≤ l from hul]
    linarith only [h₁,h₂,h₃,h₅,mul_le_mul_of_nonneg_left hv h₇,
      mul_le_mul_of_nonneg_right h₈ he]
  exact ⟨test_whole hn hd hz ht,fun u hu => hi t u le_rfl hu.1 hu.2,
    fun u hu => hi u (t+s) hu.1 hu.2 le_rfl,
    fun u l hu hul hl => (hi u l hu hul hl).raise (by linarith)⟩

def outsideStrip (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  {ω | ¬spatialTest (N ω) (M ω) v d ν J w e t s}

def badInterval (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (d : Time)
    (ν J w e : ℝ) (t s : Time) :=
  {ω | ¬allDistances (N ω) (M ω) v d ν J w e t s}

lemma leaf_failure_jar (hc : Inputs μ P N M) (hν : 2*|ν| ≤ J) (hJ : 2 ≤ J)
    (hs : (s:ℝ) ≤ 2) (hv : v w ≤ e) (he : 0 ≤ e) (d t : Time) :
    P.real (badInterval N M v d ν J w e t s) ≤
      P.real (outsideStrip N M v d ν J w e t s) := by
  apply real_event_le
  filter_upwards [search_event hc.1] with ω h hfail htest
  exact hfail (fun _ hz => test_leaf_jar h.1 h.2 hν hs hv he hJ hz htest)

lemma split_failure_jar (hc : Inputs μ P N M) (hJ : 0 < J)
    (hL : 0 < L) (hs : 0 < (s:ℝ)) (he : 0 < e) (v : ℝ → ℝ)
    (ν w : ℝ) (d t : Time) :
    let A := badInterval N M v d ν J w (pieceTolerance L e ((s/2:Time):ℝ))
    P.real (badInterval N M v d ν J w (pieceTolerance L e s) t s) ≤
      P.real (outsideStrip N M v d ν J w (pieceTolerance L e s) t s) +
        (P.real (A t (s/2))+P.real (A (t+s/2) (s/2))) := by
  intro A
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  filter_upwards [search_event hc.1] with ω h hfail
  by_contra hf
  have h₁ := not_or.mp hf
  have h₂ := not_or.mp h₁.2
  exact hfail (half_pay h.1 h.2 hJ hL hs he (not_not.mp h₁.1)
    (not_not.mp h₂.1) (not_not.mp h₂.2))

/-- Charge a level by the square of the duration ratio. The two
children together use at most half their parent's total budget. -/
lemma dyadic_total_jar (hc : Inputs μ P N M) (hν : 2*|ν| ≤ J) (hJ : 2 ≤ J)
    (hL : 0 < L) (he : 0 < e) (d : Time)
    (hp : ∀ s : Time, 1 ≤ (s:ℝ) → (s:ℝ) ≤ L →
      v w ≤ pieceTolerance L e s ∧ ∀ t : Time,
        P.real (outsideStrip N M v d ν J w (pieceTolerance L e s) t s) ≤ Y*((s:ℝ)/L)^2)
    (s : Time) (hs : 1 ≤ (s:ℝ)) (hl : (s:ℝ) ≤ L) (t : Time) :
    P.real (badInterval N M v d ν J w (pieceTolerance L e s) t s) ≤ 2*Y*((s:ℝ)/L)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (s:ℝ)
  induction k generalizing s t with
  | zero => simp only [Nat.cast_zero] at hk; linarith
  | succ k ih =>
    obtain ⟨hv,hp'⟩ := hp s hs hl
    have hs' := zero_lt_one.trans_le hs
    by_cases h : (s:ℝ) ≤ 2
    · refine (leaf_failure_jar hc hν hJ h hv (tolerance_pos he hs' hL).le d t).trans ?_
      linarith only [hp' t,measureReal_nonneg
        (μ:=P) (s:=outsideStrip N M v d ν J w (pieceTolerance L e s) t s)]
    have hm : ((s/2:Time):ℝ) = (s:ℝ)/2 := by simp
    push_cast at hk
    have h₁ : 1 ≤ ((s/2:Time):ℝ) := by linarith
    have h₂ : ((s/2:Time):ℝ) ≤ L := by linarith
    have h₃ : ((s/2:Time):ℝ) < k := by linarith
    refine (split_failure_jar hc (by linarith : 0 < J) hL hs' he v ν w d t).trans ?_
    refine (add_le_add (hp' t)
      (add_le_add (ih _ h₁ h₂ t h₃) (ih _ h₁ h₂ (t+s/2) h₃))).trans ?_
    rw [hm]
    exact le_of_eq (by ring)

end TetrominoDeposition.Sh.Link.MarkRanges
