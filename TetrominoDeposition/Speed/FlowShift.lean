/-
Le Chen. The bond difference of two real flows at bond i is one fixed measurable function of
the gradient pair field shifted by i and of the clocks and marks shifted by i. Profiles enter
only through their gradients because the flow commutes with adding a constant. (M4e).
-/
module

public import TetrominoDeposition.Speed.ProfileMass
public import TetrominoDeposition.Cell.RealReader
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Stop

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- The profile with gradients g and value 0 at 0. -/
def integ (g : ℤ → ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then ∑ j ∈ Finset.range x.toNat, g j
  else -∑ j ∈ Finset.range (-x).toNat, g (x + j)

lemma integ_grad (h : Profile ℝ) : integ (grad h) = fun x => h x - h 0 := by
  funext x
  unfold integ grad
  split_ifs with hx
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have := Finset.sum_range_sub (fun j : ℕ => h j) m
    simp only [Int.toNat_natCast]
    push_cast at this ⊢
    exact this
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x by omega)
    have := Finset.sum_range_sub (fun j : ℕ => h (x + j)) m
    rw [hm, Int.toNat_natCast]
    have e : x + (m : ℤ) = 0 := by omega
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, e, add_zero, Nat.cast_zero] at this
    linarith

lemma integ_measurable : Measurable (fun g : ℤ → ℝ => integ g) := by
  refine Measurable.of_eval fun x => ?_
  unfold integ
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      show Measurable fun g : ℤ → ℝ => g j from measurable_pi_apply _
  · have hs : Measurable fun g : ℤ → ℝ => ∑ j ∈ Finset.range (-x).toNat, g (x + j) :=
      Finset.measurable_sum _ fun j _ =>
        show Measurable fun g : ℤ → ℝ => g (x + j) from measurable_pi_apply _
    exact measurable_neg.comp hs

variable {n : Counts} {b : Bits}

/-- The flow commutes with adding a constant. -/
lemma flow_add_const (hn : good n) (h : Profile ℝ) (c : ℝ) (r : Time) :
    flowOf n b (fun x => h x + c) r = fun y => flowOf n b h r y + c := by
  funext y
  obtain ⟨x, q, hp, hf⟩ := winner (b := marks b) hn (zero_le : (0:Time) ≤ r) h y
  obtain ⟨x', q', hp', hf'⟩ := winner (b := marks b) hn (zero_le : (0:Time) ≤ r)
    (fun x => h x + c) y
  have s1 := score_le (b := marks b) hn (zero_le : (0:Time) ≤ r) h hp'
  have s2 := score_le (b := marks b) hn (zero_le : (0:Time) ≤ r) (fun x => h x + c) hp
  change flow realStep n (marks b) 0 (fun x => h x + c) r y =
    flow realStep n (marks b) 0 h r y + c
  linarith

/-- The bond difference at bond 0 of the flows from the profiles integrating
a gradient pair field, on given clocks and marks. -/
def bondRead (r : Time) (v : ℤ → ℝ × ℝ) (m : Counts × Marks) : ℝ :=
  |grad (flow realStep m.1 m.2 0 (integ fun x => (v x).1) r) 0 -
    grad (flow realStep m.1 m.2 0 (integ fun x => (v x).2) r) 0|

lemma bondRead_measurable (r : Time) :
    Measurable (fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) => bondRead r q.1 q.2) := by
  have hflow : ∀ (c : Bool) (y : ℤ), Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
      flow realStep q.2.1 q.2.2 0 (integ fun x => if c then (q.1 x).1 else (q.1 x).2) r y := by
    intro c y
    obtain ⟨R, hR, he⟩ := real_flow_causal 0 r y
    simp_rw [he]
    have hv : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
        integ fun x => if c then (q.1 x).1 else (q.1 x).2 := by
      have hc : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
          fun x => if c then (q.1 x).1 else (q.1 x).2 := by
        refine Measurable.of_eval fun x => ?_
        cases c
        · exact measurable_snd.comp ((measurable_pi_apply x).comp measurable_fst)
        · exact measurable_fst.comp ((measurable_pi_apply x).comp measurable_fst)
      exact integ_measurable.comp hc
    exact hR.comp (((measurable_stopped r).comp measurable_snd).prodMk hv)
  have h1 := hflow true
  have h2 := hflow false
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
  unfold bondRead grad
  exact continuous_abs.measurable.comp
    (((h1 1).sub (h1 0)).sub ((h2 1).sub (h2 0)))

/-- The bond difference at bond i through the shifted field and clocks. -/
theorem bond_shift (hn : good n) (p : Pair) (r : Time) (i : ℤ) :
    bondDiff (flowOf n b p.1 r) (flowOf n b p.2 r) i =
      bondRead r (shift i (gradPair p)) (shift i n, shiftMarks i (marks b)) := by
  have key : ∀ h : Profile ℝ, ∀ k : ℤ,
      flow realStep (shift i n) (shiftMarks i (marks b)) 0
        (integ fun x => grad h (x + i)) r k = flowOf n b h r (k + i) - h i := by
    intro h k
    have e1 : (integ fun x => grad h (x + i)) = shift i (fun x => h x + (-h i)) := by
      have : (fun x => grad h (x + i)) = grad (shift i h) := by
        funext x; simp only [grad, shift]; ring_nf
      rw [this, integ_grad]
      funext x; simp only [shift, zero_add]; ring
    rw [e1, translate_flow reads_real hn]
    have e2 := flow_add_const (b := b) hn h (-h i) r
    change shift i (flowOf n b (fun x => h x + -h i) r) k = _
    rw [e2]
    simp only [shift]
    ring
  unfold bondRead bondDiff grad
  simp only [shift, gradPair]
  rw [key p.1 (0+1), key p.1 0, key p.2 (0+1), key p.2 0]
  rw [show (0 : ℤ) + 1 + i = i + 1 by ring, zero_add]
  congr 1
  ring

end TetrominoDeposition.Speed
