/- Le Chen. I2, L:sh-i2. Adapted from Sh/Equilibrium/Growth for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Window
public import TetrominoDeposition.Speed.FlowShift

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium

open Graphical Cell Speed

variable {n : Counts}

/-- The winning path from h: its start, its value and its length. -/
lemma winner_near (hp : PathMaxima) (hn : good n) (hd : exactDepth n) (h : Profile ℝ)
    {r t : Time} (hrt : r ≤ t) (y : ℤ) :
    ∃ (x : ℤ) (v : ℝ), |x - y| ≤ (depthAt n t y : ℤ) ∧ 0 ≤ v ∧ v ≤ depthAt n t y ∧
      flowOf n h r y = h x + v := by
  have hm := ((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 0 r zero_le y
  obtain ⟨x, v, cs, ⟨⟨q, hroute⟩, rfl⟩, hf⟩ := (hm.2.2.2 h).1
  obtain ⟨hs, hxy, -, -⟩ := ((route_bounds _ _ _ _ _ _ _ _ hroute).2.2 .output).2 full rfl
  have hseek : seek .output n {0} {-1,0,1} 0 t y cs.length :=
    series_mono hs (Ioc_subset_Ioc_right hrt)
  have hlen : cs.length ≤ depthAt n t y :=
    (hd .output {0} {-1,0,1} 0 t zero_le y cs.length).mp hseek
  refine ⟨x, reward (3/4) cs, hxy.trans (by exact_mod_cast hlen), ?_, ?_, hf⟩
  · refine le_trans ?_ (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).1
    positivity
  · exact (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).2.trans (by exact_mod_cast hlen)

/-- The anchors never go below the start. -/
lemma flow_ge (hp : PathMaxima) (hn : good n) (h : Profile ℝ) (r : Time) (y : ℤ) :
    h y ≤ flowOf n h r y := by
  have hm := ((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 0 r zero_le y
  have h0 := hm.2.1
  cases hb : best (3/4) n full 0 r y y with
  | bot => rw [hb] at h0; exact absurd h0 (by simp)
  | coe v =>
    rw [hb] at h0
    have hv : (0:ℝ) ≤ v := by exact_mod_cast h0
    obtain ⟨⟨cs, hc⟩, -⟩ := ((hm.2.2.1 y).2.1 v).1 hb
    have := (hm.2.2.2 h).2 ⟨y, v, cs, hc, rfl⟩
    change h y + v ≤ flowOf n h r y at this
    linarith

/-- An anchor moves by at most twice the near gradient mass plus the depth. -/
theorem flow_growth (hp : PathMaxima) (hn : good n) (hd : exactDepth n) (h : Profile ℝ)
    {r t : Time} (hrt : r ≤ t) (y : ℤ) :
    |flowOf n h r y - h y| ≤ 2 * gradMass h y (depthAt n t y) + depthAt n t y := by
  obtain ⟨x, v, hx, -, hv, hf⟩ := winner_near hp hn hd h hrt y
  have hnear := (abs_le.mp (near_diff h hx)).2
  rw [abs_of_nonneg (by simpa using flow_ge hp hn h r y), hf]
  linarith

/-- One bond of two flows stays within the start bond plus four growth terms. -/
theorem bond_growth (hp : PathMaxima) (hn : good n) (hd : exactDepth n)
    (h h' : Profile ℝ) {r t : Time} (hrt : r ≤ t) (i : ℤ) :
    bondDiff (flowOf n h r) (flowOf n h' r) i ≤ bondDiff h h' i +
      (2 * gradMass h (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
      (2 * gradMass h i (depthAt n t i) + depthAt n t i) +
      (2 * gradMass h' (i+1) (depthAt n t (i+1)) + depthAt n t (i+1)) +
      (2 * gradMass h' i (depthAt n t i) + depthAt n t i) := by
  have a1 := flow_growth hp hn hd h hrt (i+1)
  have a2 := flow_growth hp hn hd h hrt i
  have a3 := flow_growth hp hn hd h' hrt (i+1)
  have a4 := flow_growth hp hn hd h' hrt i
  unfold bondDiff
  set F := flowOf n h r
  set G := flowOf n h' r
  have e : (F (i+1) - G (i+1)) - (F i - G i) =
      ((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i)
        - (G (i+1) - h' (i+1)) + (G i - h' i) := by ring
  rw [e]
  have t1 := abs_add_le (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i)
        - (G (i+1) - h' (i+1))) (G i - h' i)
  have t2 := abs_sub (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1)) - (F i - h i))
    (G (i+1) - h' (i+1))
  have t3 := abs_sub (((h (i+1) - h' (i+1)) - (h i - h' i)) + (F (i+1) - h (i+1))) (F i - h i)
  have t4 := abs_add_le ((h (i+1) - h' (i+1)) - (h i - h' i)) (F (i+1) - h (i+1))
  linarith

/-- The evolution commutes with adding a constant. -/
lemma flow_add_const (hp : PathMaxima) (hn : good n) (h : Profile ℝ) (c : ℝ) (r : Time) :
    flowOf n (fun x => h x + c) r = fun y => flowOf n h r y + c := by
  funext y
  have m1 := (((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 0 r zero_le y).2.2.2 h
  have m2 := (((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 0 r zero_le y).2.2.2 (fun x => h x + c)
  obtain ⟨x, v, cs, hm, e⟩ := m1.1
  obtain ⟨x', v', cs', hm', e'⟩ := m2.1
  have s1 := m1.2 ⟨x', v', cs', hm', rfl⟩
  have s2 := m2.2 ⟨x, v, cs, hm, rfl⟩
  change flowOf n h r y = _ at e
  change flowOf n (fun x => h x + c) r y = _ at e'
  change _ ≤ flowOf n h r y at s1
  change _ ≤ flowOf n (fun x => h x + c) r y at s2
  linarith

lemma marks_full_shift (d : ℤ) : shiftMarks d (marks full) = marks full := rfl

/-- The bond difference at bond 0 of the flows from the profiles integrating
a gradient pair field, on given clocks and marks. -/
def bondRead (r : Time) (v : ℤ → ℝ × ℝ) (m : Counts × Marks) : ℝ :=
  |grad (flow (step (3/4)) m.1 m.2 0 (integ fun x => (v x).1) r) 0 -
    grad (flow (step (3/4)) m.1 m.2 0 (integ fun x => (v x).2) r) 0|

lemma bondRead_measurable (hp : PathMaxima) (r : Time) :
    Measurable (fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) => bondRead r q.1 q.2) := by
  have hflow : ∀ (c : Bool) (y : ℤ), Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
      flow (step (3/4)) q.2.1 q.2.2 0 (integ fun x => if c then (q.1 x).1 else (q.1 x).2) r y := by
    intro c y
    obtain ⟨R, hR, he⟩ := (hp (3/4) (by constructor <;> norm_num)).1 0 r y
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
theorem bond_shift (hp : PathMaxima) (hn : good n) (p : Pair) (r : Time) (i : ℤ) :
    bondDiff (flowOf n p.1 r) (flowOf n p.2 r) i =
      bondRead r (shift i (gradPair p)) (shift i n, shiftMarks i (marks full)) := by
  have key : ∀ h : Profile ℝ, ∀ k : ℤ,
      flow (step (3/4)) (shift i n) (shiftMarks i (marks full)) 0
        (integ fun x => grad h (x + i)) r k = flowOf n h r (k + i) - h i := by
    intro h k
    have e1 : (integ fun x => grad h (x + i)) = shift i (fun x => h x + (-h i)) := by
      have : (fun x => grad h (x + i)) = grad (shift i h) := by
        funext x; simp only [grad, shift]; ring_nf
      rw [this, integ_grad]
      funext x; simp only [shift, zero_add]; ring
    rw [e1, translate_flow reads_one hn]
    have e2 := flow_add_const hp hn h (-h i) r
    change shift i (flowOf n (fun x => h x + -h i) r) k = _
    rw [e2]
    simp only [shift]
    ring
  unfold bondRead bondDiff grad
  simp only [shift, gradPair]
  rw [key p.1 (0+1), key p.1 0, key p.2 (0+1), key p.2 0]
  rw [show (0 : ℤ) + 1 + i = i + 1 by ring, zero_add]
  congr 1
  ring

end TetrominoDeposition.Sh.Upright.Equilibrium
