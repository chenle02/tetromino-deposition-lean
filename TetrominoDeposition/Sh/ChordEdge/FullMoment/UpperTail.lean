/-
Le Chen. P:sh-chord B5. A moving box and an extra window within the horizon. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.SmallTail
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Attach
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Cover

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

/-- The error from moving the centre to an integer is at most one site. -/
lemma near_centre (h : 1 ≤ d/384*a) {y : ℤ}
    (hy : |(y:ℝ)-(⌊(1-d/2)*a⌋:ℤ)| ≤ ⌊d/384*a⌋₊) :
    |(y:ℝ)-(1-d/2)*a| ≤ d/16*a/12 := by
  have hv := hy.trans (Nat.floor_le (zero_le_one.trans h))
  have hi := Int.floor_le ((1-d/2)*a)
  have hi' := Int.lt_floor_add_one ((1-d/2)*a)
  rw [abs_le] at hv ⊢
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- The error scale for the appended interval fits inside half the target excess. -/
lemma pay (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ r)
    (hcost : C * scale μ P N B v T a ≤ b/2 * scale μ P N B v T r)
    (hb : 0 < b) {F : ℝ}
    (hh : b*scale μ P N B v T r + r*v + (a*v-C*scale μ P N B v T a) ≤ F) :
    b/4 * scale μ P N B v T (r+a) ≤ |F - (r+a)*v| := by
  have he := mul_le_mul_of_nonneg_left
    (scale_extend (μ := μ) (P := P) (N := N) (B := B) (v := v) (T := T) hr ha.le ha')
    (by positivity : 0 ≤ b/4)
  exact le_trans (by linarith only [he,hh,hcost]) (le_abs_self _)

/-- D. Only the second half of a split needs the small tail. For its length r we have 2r ≤ T, so
the extra interval fits inside T. -/
theorem upper_tail (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (hf : SmallFlat μ P N B v) (hd : 0 < d) (hj : Join μ P N B v d)
    (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r+r ≤ T →
      P.real {ω | b * scale μ P N B v T r ≤
        cap (chordTime μ r) (r*v) ⌊2*r⌋₊ 0 (recordOf N B ω)} ≤ η := by
  obtain ⟨C,hC,h⟩ := hj (1/2) (by norm_num)
  obtain ⟨α,hα,hα',hcst⟩ := shrink hC hb
  let K := 4/(d/384*α)+1
  have hK : 0 < K := by unfold K; positivity
  have he := flat_tail hf (by positivity : 0 < b/4) (by positivity : 0 < η/(K*2))
  have ht : Tendsto (fun r : ℝ => α*r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hα).2 tendsto_id
  have hs : Tendsto (fun r : ℝ => d/384*(α*r)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity : 0 < d/384)).2 ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually h,hs.eventually (eventually_ge_atTop 1),
    (tendsto_id.atTop_add_atTop ht).eventually he] with r hr hc' hs' hl
  intro T hT
  let a := α*r
  let i := ⌊(1-d/2)*a⌋
  let n := ⌊d/384*a⌋₊
  let M := scale μ P N B v T r
  have hr0 := zero_lt_one.trans_le hr
  have ha : 0 < a := mul_pos hα hr0
  have ha' : a ≤ r := mul_le_of_le_one_left hr0.le hα'
  have haT : r+a ≤ T := (add_le_add le_rfl ha').trans hT
  have hM : 0 < M := zero_lt_one.trans_le (Boxes.scale_one hr)
  have hcost : C * scale μ P N B v T a ≤ b/2 * M := by
    rw [show a = α*r from rfl,scale_mul hα.le hr0.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcst hM.le
  have hcount : (Edge.nbox ⌊2*r⌋₊ n : ℝ) ≤ K := by
    refine (Edge.nbox_le' hs' (Nat.sub_one_lt_floor _)
      (Nat.floor_le (by positivity : 0 ≤ 2*r))).trans_eq ?_
    unfold K
    field_simp
    ring
  refine (cap_tail hc _ _ _ n i _).trans ?_
  have hc'' := hc' T (ha'.trans (by linarith : r ≤ T))
  have hu := attach (H := r*v) (n := n) (i := i) hc (chordTime μ r)
    (chordTime μ a) (mul_pos hb hM) (fun y hy => hc'' y (near_centre hs' hy))
  rw [← TwoOutputs.age_time hμ hr0.le ha.le] at hu
  refine le_trans (mul_le_mul hcount hu measureReal_nonneg hK.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hl T haT)) (by norm_num : (0:ℝ) ≤ 2))
    hK.le) ?_
  · intro ω hω
    exact pay hr0 ha ha' hcost hb
      (F := chordScore μ N B (r+a) 0 0 ω) hω
  · exact le_of_eq (by field_simp)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
