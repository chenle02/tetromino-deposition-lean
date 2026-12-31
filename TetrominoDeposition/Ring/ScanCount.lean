/-
Le Chen. Counting the two finite searches. Book, Chapters 4 and 6.
We adapt the ordered path count in M. D. Penrose, Growth and roughness of the interface for
ballistic deposition (2008).
-/
module

public import TetrominoDeposition.Ring.ScanLaw
public import TetrominoDeposition.Ring.Chain
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → ℕ → ZMod L}

def canScan (J C : Finset ℤ) (x : ZMod L) (k : ℕ) (w : List (ZMod L)) : Prop :=
  ∃ y, Chain J C w x y k

omit [NeZero L] in
lemma scan_cases (J C : Finset ℤ) (x a : ZMod L) (k : ℕ) (w : List (ZMod L))
    (h : canScan J C x (k+1) (a :: w)) :
    canScan J C x (k+1) w ∨
      ∃ b ∈ J, ∃ c ∈ C, a = x - b ∧ canScan J C (x - (b : ZMod L) + (c : ZMod L)) k w := by
  obtain ⟨y,hy⟩ := h
  cases hy with
  | skip _ h => exact .inl ⟨y,h⟩
  | take hb hc h =>
    exact .inr ⟨_,hb,_,hc,(add_sub_cancel_right _ _).symm,y,
      by rw [add_sub_cancel_right]; exact h⟩

lemma scan_probability_step (h : IID P (uniformOn univ) X) {i : ℕ} {w : List ℕ}
    (hi : i ∉ w) (J C : Finset ℤ) (x : ZMod L) (k : ℕ)
    {r : ℝ} (hr : ∀ z, P.real {ω | canScan J C z k (w.map (X ω))} ≤ r) :
    P.real {ω | canScan J C x (k+1) ((i :: w).map (X ω))} ≤
      P.real {ω | canScan J C x (k+1) (w.map (X ω))} +
        (J.card * C.card : ℝ) / L * r := by
  let E (b c : ℤ) := {ω | X ω i = x - b ∧ canScan J C (x - (b : ZMod L) + (c : ZMod L)) k (w.map (X ω))}
  have hb (b c : ℤ) : P.real (E b c) ≤ (1 / (L : ℝ)) * r :=
    (scan_split h hi (x-b) (canScan J C (x-(b : ZMod L)+(c : ZMod L)) k)).trans_le
      (mul_le_mul_of_nonneg_left (hr _) (by positivity))
  refine (measureReal_mono (s₂ := {ω | canScan J C x (k+1) (w.map (X ω))} ∪
    ⋃ b ∈ J, ⋃ c ∈ C, E b c) ?_).trans ((measureReal_union_le _ _).trans ?_)
  · intro ω hω
    rcases scan_cases J C x (X ω i) k (w.map (X ω)) hω with hs | ⟨b,hb,c,hc,he⟩
    · exact Or.inl hs
    · exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,mem_iUnion₂.mpr ⟨c,hc,he⟩⟩)
  · refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ b ∈ J, P.real (⋃ c ∈ C, E b c) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ J, ∑ _c ∈ C, (1 / (L : ℝ)) * r := by
        exact Finset.sum_le_sum fun b _ => (measureReal_biUnion_finset_le C (E b)).trans
          (Finset.sum_le_sum fun c _ => hb b c)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- Pascal recursion counts ordered choices of ranks. The union bound
runs over offsets, even if their residues coincide. -/
lemma scan_probability (h : IID P (uniformOn univ) X) (J C : Finset ℤ)
    {w : List ℕ} (hw : w.Nodup) (k : ℕ) (x : ZMod L) :
    P.real {ω | canScan J C x k (w.map (X ω))} ≤
      (w.length.choose k : ℝ) * ((J.card * C.card : ℝ) / L)^k := by
  induction w generalizing k x with
  | nil =>
    cases k with
    | zero => simp
    | succ k =>
      have he : {ω | canScan J C x (k+1) (([] : List ℕ).map (X ω))} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ω ⟨y,hy⟩
        cases hy
      rw [he,measureReal_empty]
      positivity
  | cons i w ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨hi,hw⟩ := List.nodup_cons.mp hw
      refine (scan_probability_step h hi J C x k (ih hw k)).trans ?_
      refine (add_le_add (ih hw (k+1) x) le_rfl).trans_eq ?_
      rw [List.length_cons,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

end TetrominoDeposition.Ring
