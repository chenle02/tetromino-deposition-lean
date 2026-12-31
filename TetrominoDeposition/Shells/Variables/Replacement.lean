/-
Le Chen. Replacing a segment without changing the two outer prices. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Extrema

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {l g r q : History} {e : Layer} {v s : ℝ} {z : ℤ}

lemma paste (hc : Cutting X)
    (hl : Endpoints X o a b i x l) (hg : Endpoints X o b d x y g)
    (hr : Endpoints X o d e y z r) (v : ℝ) :
    ∃ q, Endpoints X o a e i z q ∧ q.cost v = l.cost v + g.cost v + r.cost v := by
  have hmid := join_endpoints hc hl hg
  exact ⟨_,join_endpoints hc hmid hr,
    (cost_join v (hmid.1.2.2.trans hr.1.2.1.symm)).trans
    (congrArg (· + r.cost v) (cost_join v (hl.1.2.2.trans hg.1.2.1.symm)))⟩

/-- The option and the layers can depend on the comparison. Their
times, and both sites, must be the same as on the segment under test. -/
def Comparison (X : AxisZ) (v s : ℝ) (p : History) : Prop :=
  ∃ (o : ZeroOption) (a b : Layer), IsLayer o a ∧ IsLayer o b ∧
    time a = time p.first ∧ time b = time p.last ∧
    ∀ q, Endpoints X o a b p.start p.finish q → p.cost v ≤ q.cost v + s

lemma Optimal.piece (h : Optimal X o v p) (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    Comparison X v 0 (p.restrict a b) := by
  refine ⟨o,a,b,ha.1,hb.1,rfl,rfl,?_⟩
  intro q hq
  have hl := cut_endpoints hc hp (on_first hp) ha ha.2.1
  rw [at_first hp] at hl
  have hr := cut_endpoints hc hp hb (on_last hp) hb.2.2
  rw [(cut_endpoints hc hp ha hb hab).2.2] at hq
  obtain ⟨w,hw,he⟩ := paste hc hl hq hr v
  have hh := h w hw
  rw [he,cost_three hc hp ha hb hab] at hh
  linarith

lemma Frame.efficient (f : Frame D j X T A) (sm : SlowEnough D T A)
    (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
    (len : p.duration = T) (pace : Paced D T A p)
    (test : Comparison X D.v s p) (slack : s ≤ A^3*D.S.B T) : Efficient D T A p := by
  obtain ⟨o',a,b,ha,hb,ta,tb,h⟩ := test
  have hlen : elapsed a b = T := by rw [elapsed,tb,ta]; exact len
  obtain ⟨q,hq,hq'⟩ := f.small_conn sm ha hb (t.1.trans ta.ge) (tb.le.trans t.2.1)
    hlen (box_first hp box) (box_finish hp box)
    (le_trans pace (mul_le_mul_of_nonneg_right (f.A_power (by decide : 4 ≤ 5)) f.hW.le))
  rw [Efficient,PriceAt,len]
  unfold displacement
  linarith only [h _ hq,hq',slack]

end TetrominoDeposition.Shells.Variables
