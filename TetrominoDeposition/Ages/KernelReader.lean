/-
Le Chen. Kernel input, third clause: the passage on a deterministic slab is read measurably
from the restarted piece. Book, Chapter 14. A step towards KernelSupply (Ages/InputTarget.lean).
-/
module

public import TetrominoDeposition.Ages.KernelLaw
public import TetrominoDeposition.Ages.GapConfinedTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell Confined

universe v

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every list of predecessors stays within the sum of its offsets. -/
lemma confined_sum (cs : List ℤ) (y : ℤ) :
    confined (|(y:ℝ)| + (cs.map fun c : ℤ => |(c:ℝ)|).sum) cs y := by
  induction cs generalizing y with
  | nil => intro j; simp [tracedSites]
  | cons c cs ih =>
    intro j
    have hs : 0 ≤ (cs.map fun c : ℤ => |(c:ℝ)|).sum :=
      List.sum_nonneg (by simp)
    cases j with
    | zero =>
      simp only [tracedSites, List.map_cons, List.sum_cons]
      linarith [abs_nonneg (c:ℝ)]
    | succ k =>
      simp only [tracedSites, List.map_cons, List.sum_cons]
      have h1 := ih (y+c) k
      have h2 : |((y+c : ℤ) : ℝ)| ≤ |(y:ℝ)| + |(c:ℝ)| := by
        push_cast; exact abs_add_le _ _
      linarith

/-- Weights of words from x to y in the field, on (0,T]. -/
def wordWeights (T : Time) (F : ClockField) (x y : ℤ) : Set ℤ :=
  {q | ∃ cs, word F T cs y (Ioc 0 T) x q}

/-- The reader: k is the largest weight of a word. -/
def reads (T : Time) (F : ClockField) (x y k : ℤ) : Prop :=
  k ∈ wordWeights T F x y ∧ ∀ q, q ∈ wordWeights T F x y → q ≤ k

lemma wordWeights_meas (T : Time) (x y q : ℤ) :
    MeasurableSet {F | q ∈ wordWeights T F x y} :=
  test_exists fun cs => word_meas T cs x y q (fun _ => Ioc 0 T)
    fun i p => arrive_meas T i p measurableSet_Ioc

lemma reads_meas (T : Time) (x y k : ℤ) : MeasurableSet {F | reads T F x y k} :=
  both (wordWeights_meas T x y k)
    (test_forall fun q => test_imp (wordWeights_meas T x y q) (test_const _))

/-- On a regular sample the words of the shifted piece are the routes on the slab. -/
lemma wordWeights_slab {a p : ℝ} {i : ℤ} {ω : Ω} {X : Diagram Ω} (hn : regular (X.N ω))
    (x y : ℤ) :
    wordWeights (X.physical p) (fun b => X.piece a p ω (b.1+i,b.2)) x y =
      weightsAt (X.N ω) (marks (X.B ω)) (X.slab a p).val.1 (X.slab a p).val.2
        (x+i) (y+i) := by
  ext q
  constructor
  · rintro ⟨cs,hw⟩
    exact ⟨cs,(word_iff hn (tracks_record X a p _ i ω) (confined_sum cs y) Subset.rfl
      (moved_closed _ 0 _)).mp hw⟩
  · rintro ⟨cs,hr⟩
    exact ⟨cs,(word_iff hn (tracks_record X a p _ i ω) (confined_sum cs y) Subset.rfl
      (moved_closed _ 0 _)).mpr hr⟩

/-- Clause 3 of `KernelInput`, with the reader `reads`. -/
lemma kernel_reader (X : Diagram Ω) (h : LineInput.{v}) (p : ℝ) :
    (∀ x y k, MeasurableSet {f | reads (X.physical p) f x y k}) ∧
    ∀ a : ℝ, 0 ≤ a → ∀ i : ℤ, ∀ᵐ ω ∂X.law, ∀ x y k : ℤ,
      reads (X.physical p) (fun b => X.piece a p ω (b.1+i,b.2)) x y k ↔
        passage (X.N ω) (marks (X.B ω)) (X.slab a p).val.1 (X.slab a p).val.2
          (x+i) (y+i) = ↑k := by
  refine ⟨reads_meas _, fun a _ i => ?_⟩
  filter_upwards [X.kernel_search] with ω hω x y k
  obtain ⟨U,-,hU⟩ := h.1
  have hs := (hU (X.N ω) hω.1 (marks (X.B ω))).2 _ _ (X.slab a p).property (y+i)
  rw [(hs.2.2.1 (x+i)).2.1 k, ← wordWeights_slab hω.1.1 x y]
  exact Iff.rfl

end TetrominoDeposition.Ages.Diagram
