/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Step
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Increment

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

variable {r M v ε τ D A : ℝ} {χ : Counts × Marks → ℤ × ℤ}

omit [IsProbabilityMeasure μ] in
lemma diff_dom (hc : Inputs μ P N B) (M s : ℝ) (i j : ℤ) (x : ℝ) :
    |x| ≤ diff μ P N B M s i j x := by
  have hi := age_int hc s i
  have hj := age_int hc s j
  have hd : Integrable (fun ω => (chordScore μ N B s 0 j ω - chordScore μ N B s 0 i ω)/M) P :=
    (hj.sub hi).div_const _
  have h := abs_integral_le_integral_abs (μ := P)
    (f := fun ω => x + (chordScore μ N B s 0 j ω - chordScore μ N B s 0 i ω)/M)
  rw [integral_add (integrable_const _) hd,
    integral_const,probReal_univ,one_smul,integral_div,integral_sub hj hi,
    age_same hc,age_same hc,sub_self,zero_div,add_zero] at h
  exact h

def sep (D r : ℝ) (i j : ℤ) := ((j : ℝ)-i)/r-2*D

def Active (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (χ : Counts × Marks → ℤ × ℤ) (D r M ε τ : ℝ) : Prop :=
  ∀ i j : ℤ, D*r ≤ |(j:ℝ)-i| →
    Moves P (fun ω => (chordScore μ N B r 0 j ω - chordScore μ N B r 0 i ω)/M)
      (fun ω => (prize μ N B χ r j ω - prize μ N B χ r i ω)/M)
      (fun ω => ((offset μ N B χ r j ω : ℝ) - offset μ N B χ r i ω)/r) ε τ

def Stage (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (D A r M s reward debt : ℝ) : Prop :=
  ∀ (i j : ℤ) (x : ℝ), barrier A (sep D r i j) x + reward ≤
    8*A * diff μ P N B M s i j x + 16*A * (debt/M)

/-- Inside the central region, use the same fresh block at both sites.
The lower estimate for the renewed state is explicitly integrable. -/
lemma interior (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hD : 1 ≤ D)
    (hr : 0 < r) (hM : 0 < M) (hw : NearAt μ P N B v M r τ χ)
    (hA : 0 < A) (hl : 32/A^2 ≤ ε^2/8) (ht : (5+32*A^2)*τ^2 ≤ ε^2/8)
    (hact : Active μ P N B χ D r M ε τ) {s R L : ℝ} (hs : 0 ≤ s)
    (ih : Stage μ P N B D A r M s R L)
    (i j : ℤ) (x : ℝ) (hz : |sep D r i j| < 1) (hx : |x| < 2*A) :
    barrier A (sep D r i j) x + (R + ε^2/8) ≤ 8*A * diff μ P N B M (s+r) i j x +
      16*A*((L + (avg μ P N B (s+r) - avg μ P N B s - (r*v - τ*M)))/M) := by
  have hd : D*r ≤ |(j:ℝ)-i| := by
    unfold sep at hz
    exact ((le_div_iff₀ hr).mp (by linarith only [hD,(abs_lt.mp hz).1] :
      D ≤ ((j:ℝ)-i)/r)).trans (le_abs_self _)
  let z := sep D r i j
  let b := fun ω => (chordScore μ N B r 0 j ω - chordScore μ N B r 0 i ω)/M
  let c := fun ω => (prize μ N B χ r j ω - prize μ N B χ r i ω)/M
  let h := fun ω => ((offset μ N B χ r j ω : ℝ) - offset μ N B χ r i ω)/r
  let f := fun ω => linStep A z x (b ω) (c ω) (h ω)
  obtain ⟨hfi,hfl⟩ := expected_step hl ht (hact i j hd) z x
  have hf : Integrable f P := hfi
  let Z := fun ω => (f ω + R - 16*A*(L/M))/(8*A)
  have hi : Integrable Z P :=
    ((hf.add (integrable_const _)).sub (integrable_const _)).div_const _
  have ha : 0 < 8*A := by positivity
  have hs' := step hμ hc hs hr hM hw i j x Z hi (by
    refine Eventually.of_forall fun ω => (div_le_iff₀ ha).mpr ?_
    have hi' := ih (i + offset μ N B χ r i ω) (j + offset μ N B χ r j ω) (x+c ω)
    have he : sep D r (i + offset μ N B χ r i ω) (j + offset μ N B χ r j ω) = z+h ω := by
      unfold h z sep
      push_cast
      ring
    rw [he] at hi'
    have hm : f ω ≤ barrier A (z+h ω) (x+c ω) := barrier_step hA hx.le _ _ _
    rw [mul_comm _ (8*A)]
    linarith only [hm,hi'])
  unfold Z at hs'
  rw [integral_div,integral_sub (hf.fun_add (integrable_const _)) (integrable_const _),
    integral_add hf (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,div_le_iff₀ ha] at hs'
  rw [add_div (L) (_-_)]
  change barrier A z x + ε^2/8 ≤ ∫ ω, f ω ∂P at hfl
  linarith only [hfl,hs']

/-- Iterate a lower bound on deterministic states. Exit is paid for by
the linear growth of the terminal test, with no random stopping index. -/
theorem iterate (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hD : 1 ≤ D)
    (hr : 0 < r) (hM : 0 < M) (hw : NearAt μ P N B v M r τ χ)
    (hA : 0 < A) (hl : 32/A^2 ≤ ε^2/8) (ht : (5+32*A^2)*τ^2 ≤ ε^2/8)
    (hact : Active μ P N B χ D r M ε τ) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) (hn : n*(ε^2/8) ≤ 8*A^2) :
    let L := avg μ P N B (s+n*r) - avg μ P N B s - n*(r*v-τ*M)
    0 ≤ L ∧ Stage μ P N B D A r M (s+n*r) (n*(ε^2/8)) L := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_self]
    refine ⟨le_rfl,fun i j x => ?_⟩
    rw [zero_div,mul_zero,add_zero]
    linarith only [barrier_le A (sep D r i j) x,mul_nonneg hA.le (abs_nonneg x),
      mul_le_mul_of_nonneg_left (diff_dom hc M s i j x) hA.le]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨hnn,hi⟩ := ih (by linarith [sq_nonneg ε])
    have hs' : 0 ≤ s+n*r := by positivity
    have hp := drift_nonneg hμ hc hs' hr hw
    have he : s+((n:ℝ)+1)*r = s+n*r+r := by ring
    simp only [Nat.cast_succ,he]
    have hnn' : 0 ≤ avg μ P N B (s+n*r+r) - avg μ P N B s - (n+1:ℝ)*(r*v-τ*M) := by
      linarith only [hp,hnn]
    refine ⟨hnn',fun i j x => ?_⟩
    by_cases hext : 1 ≤ |sep D r i j| ∨ 2*A ≤ |x|
    · have hx := exterior hA hext
      have hc' := mul_le_mul_of_nonneg_left (diff_dom hc M (s+n*r+r) i j x) hA.le
      linarith only [hx,hn,hc',mul_nonneg hA.le (div_nonneg hnn' hM.le)]
    have hext := not_or.mp hext
    have ha := interior hμ hc hD hr hM hw hA hl ht hact hs' hi i j x (lt_of_not_ge hext.1) (lt_of_not_ge hext.2)
    rw [show ((n : ℝ)+1)*(ε^2/8) = n*(ε^2/8)+ε^2/8 by ring, show avg μ P N B (s+n*r+r) - avg μ P N B s - (n+1:ℝ)*(r*v-τ*M) =
      (avg μ P N B (s+n*r) - avg μ P N B s - n*(r*v-τ*M)) +
        (avg μ P N B (s+n*r+r) - avg μ P N B (s+n*r) - (r*v-τ*M)) by ring]
    exact ha

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
