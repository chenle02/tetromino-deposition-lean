/-
Le Chen. P:sh-chord B1. Chain travel from the full depth search. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Events
public import TetrominoDeposition.Cell.Edge.Both

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

/-- Each step can move by four. Concatenate the actual routes, including those
which do not maximize the reward for their endpoints. -/
lemma route_total {n : Counts} {m : Marks} {x q : ℕ → ℤ} (t : Time) :
    ∀ l : ℕ, (∀ j < l, q j ∈ weightsAt n m (cut t j) (cut t (j+1)) (x j) (x (j+1))) →
      ∃ cs d, Route n m 0 (x l) (Ioc 0 (cut t l)) cs (x 0) d ∧
        (∑ j ∈ Finset.range l, |x j - x (j+1)| : ℤ) ≤ 4 * cs.length
  | 0, _ => by
    refine ⟨[],0,?_,by simp⟩
    simp only [cut, Nat.cast_zero, zero_mul, Ioc_self]
    exact .stop (by simp)
  | l+1, h => by
    obtain ⟨cs,d,hs,hd⟩ := route_total t l fun j hj => h j (by omega)
    obtain ⟨a,ha⟩ := h l (by omega)
    have hb := (route_bounds _ _ _ _ _ _ _ _ ha).1
    refine ⟨a ++ cs,d + q l,
      join_route zero_le (Edge.cut_mono t (Nat.le_succ l)) ha hs, ?_⟩
    rw [Finset.sum_range_succ,List.length_append]
    push_cast
    linarith

lemma travel_depth {n : Counts} {m : Marks} {x q : ℕ → ℤ} (he : exactDepth n)
    (hr : 0 < r) (hx : Chain n m t k x q) :
    travel r k x * r ≤ 4 * (scoreDepth n 0 (initialWindow (cut t k)) .output : ℝ) := by
  obtain ⟨cs,d,hc,hd⟩ := route_total t k hx.2
  rw [hx.1] at hc
  have hs := ((route_bounds _ _ _ _ _ _ _ _ hc).2.2 .output).1
  have hh : cs.length ≤ scoreDepth n 0 (initialWindow (cut t k)) .output :=
    (he .output outputs inputs 0 (cut t k) zero_le 0 cs.length).mp hs
  have hle : (∑ j ∈ Finset.range k, |x j - x (j+1)| : ℤ) ≤
      4 * (scoreDepth n 0 (initialWindow (cut t k)) .output : ℤ) := by omega
  simp only [travel, disp, abs_div, abs_of_pos hr, ← Finset.sum_div,
    div_mul_cancel₀ _ hr.ne']
  exact_mod_cast hle

def distance (μ : Measure Mark) : ℝ := 4 * (24 * Real.exp 1 / chordClock μ + 1)

omit [IsProbabilityMeasure μ] in
lemma distance_one (hμ : 0 < chordClock μ) : 1 ≤ distance μ := by
  unfold distance
  linarith [div_pos (show 0 < 24 * Real.exp 1 by positivity) hμ]

omit [IsProbabilityMeasure μ] in
lemma duration (hμ : 0 < chordClock μ) (hr : 0 ≤ r) :
    (chordTime μ r : ℝ) = r / chordClock μ :=
  Real.coe_toNNReal _ (div_nonneg hr hμ.le)

omit [IsProbabilityMeasure μ] in
theorem travel_tail (hμ : 0 < chordClock μ) (h : Inputs μ P N B) :
    TravelTail μ P N B (distance μ) 1 := by
  intro r hr k _
  have hr' : 0 < r := by linarith
  let t := chordTime μ r
  let w := initialWindow (cut t k)
  let A := distance μ / 4 * k * r
  let H (ω : Ω) := (scoreDepth (N ω) 0 w .output : ℝ)
  obtain ⟨hi,hb⟩ := (full_depth h.1 0 w .output).2.2.2.2 1
  have he : (w.val.2 : ℝ) = k * (r / chordClock μ) := by
    simp [w,initialWindow,cut,t,duration hμ hr'.le]
  rw [he,show w.val.1 = 0 from rfl,NNReal.coe_zero,sub_zero] at hb
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (Real.exp_pos _).le) hi (Real.exp A)
  have hu := hmk.trans hb
  rw [← le_div_iff₀' (Real.exp_pos _),← Real.exp_sub] at hu
  refine le_trans (b := P.real {ω | Real.exp A ≤ Real.exp (1 * H ω)}) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [search_event h.1] with ω hω
    rintro ⟨x,q,hx,hbad⟩
    rw [Real.exp_le_exp,one_mul]
    have hu' : travel r k x * r ≤ 4 * H ω := travel_depth hω.2 hr' hx
    unfold A
    linarith [mul_lt_mul_of_pos_right hbad hr']
  · refine hu.trans ?_
    have heq : Real.exp 1 * (24 * (k * (r / chordClock μ))) - A = -(1 * k * r) := by
      unfold A distance
      ring
    rw [heq]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (distance_one hμ)

end TetrominoDeposition.Sh.ChordEdge.Boxes
