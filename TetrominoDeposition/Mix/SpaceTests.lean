/-
Le Chen. L:mix-a5: the local tests of the two bonds at one site, from the
spatial test at slope one. Used at a winner and at the change of colour (step 2). Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeshTests
public import TetrominoDeposition.Mix.SpaceLevels

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell Cell.IncrementSupply

universe v

/-- Both bonds at the site i are at most z in sticky units, at the age r. -/
def BondsCalm {S : Type v} [MeasurableSpace S] (X : Diagram S) (r : Time) (z : ℝ) (i : ℤ)
    (ω : S) : Prop :=
  ∀ j : ℤ, |(j:ℝ) - i| ≤ 1 → |X.score 0 r 0 j ω - X.score 0 r 0 i ω| ≤ z

/-- The tests of the bonds at the site k + y, for the levels 2^n with n at least two. -/
theorem bond_tests (hS : UniformSpatialSlope.{v}) {om : ℝ} (h0 : 0 < om) (h1 : om < 1) :
    ∃ K c₀ : ℝ, 0 ≤ K ∧ 0 < c₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : Time)
      (n : ℕ), 2 ≤ n → ∀ y : ℤ,
        Tests X om (16 * 2^n) r (1/32) K c₀ 0 fun k ω => BondsCalm X r (2^n - 1) (k + y) ω := by
  obtain ⟨p,-,hS⟩ := hS
  obtain ⟨C,c,hC,hc,hS⟩ := hS om h0 h1
  refine ⟨max C 1 + max C 1 * (1/32 : ℝ)⁻¹ ^ 0,c/2,by positivity,by positivity,?_⟩
  intro S _ X r n hn y
  have h4 : (4:ℝ) ≤ 2^n := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two hn
  have key := space_tests (X := X) (r := r) (n := 0) (h := 16 * 2^n) (ρ := 1/32)
    (K := max C 1) hS (by linarith) (by norm_num) (by positivity) (le_max_left _ _) hc h0 h1
    ({()} : Finset Unit) (fun _ => y) (fun _ => r) (fun _ => 1) (2^n - 2) (by linarith)
    (by simp) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  refine key.imp ?_
  filter_upwards [layer_score X] with ω hω k hk j hj
  have := hk () (Finset.mem_singleton_self _) j (by simpa using hj)
  rw [hω, hω] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The drift cancels in a bond of the continuation. -/
lemma rest_bond (r : ℝ) (i j : ℤ) (ω : S) :
    X.d * (rest (X.N ω) (marks (X.B ω)) (X.physical r) j -
      rest (X.N ω) (marks (X.B ω)) (X.physical r) i) = X.score 0 r 0 j ω - X.score 0 r 0 i ω := by
  have hw : X.slab 0 r = initialWindow (X.physical r) := by
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  simp only [Diagram.score, hw, zero_div, rest]
  ring

/-- A large bond at a winner i is a bond at i or at the site after the change of colour. -/
lemma rough_centre {T : ℝ} {r : Time} {m : ℕ} {a : ℤ} {z : ℝ} {ω : S}
    (h : ω ∈ roughWin X T r m a z) :
    ∃ i : ℤ, total (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i =
        ((best (X.N ω) (marks (X.B ω)) (X.physical T) m a : ℝ) : WithBot ℝ) ∧
      (¬ BondsCalm X r (z-1) i ω ∨ ¬ BondsCalm X r (z-1) (touchCut X T r m a ω + 1) ω) := by
  obtain ⟨i,hi,hb⟩ := h
  refine ⟨i,hi,?_⟩
  by_contra hn
  rw [not_or, not_not, not_not] at hn
  obtain ⟨g1,g2⟩ := hn
  have hd := unit_pos X
  have hd1 := mesh_le_one X
  have b (j k : ℤ) (h : |X.score 0 r 0 j ω - X.score 0 r 0 k ω| ≤ z-1) :
      X.d * |rest (X.N ω) (marks (X.B ω)) (X.physical r) j -
        rest (X.N ω) (marks (X.B ω)) (X.physical r) k| ≤ z-1 := by
    rw [← rest_bond, abs_mul, abs_of_pos hd] at h
    exact h
  have flip (j k : ℤ) (h : |X.score 0 r 0 j ω - X.score 0 r 0 k ω| ≤ z-1) :
      |X.score 0 r 0 k ω - X.score 0 r 0 j ω| ≤ z-1 := by rwa [abs_sub_comm]
  have e1 := b _ _ (flip _ _ (g1 (i-1) (by push_cast; rw [abs_le]; constructor <;> linarith)))
  have e2 := b _ _ (g1 (i+1) (by push_cast; rw [abs_le]; constructor <;> linarith))
  set k := touchCut X T r m a ω with hk
  have e3 := b _ _ (flip _ _ (g2 k (by push_cast; rw [abs_le]; constructor <;> linarith)))
  have e4 := b _ _ (g2 (k+2) (by push_cast; rw [abs_le]; constructor <;> linarith))
  have all : X.d * bonds (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i ≤ z-1 := by
    unfold bonds
    change X.d * max _ (max |rest _ _ _ (k+1) - rest _ _ _ k|
      |rest _ _ _ (k+2) - rest _ _ _ (k+1)|) ≤ _
    rw [mul_max_of_nonneg _ _ hd.le, mul_max_of_nonneg _ _ hd.le, mul_max_of_nonneg _ _ hd.le]
    exact max_le (max_le e1 e2) (max_le e3 e4)
  rw [mul_add, mul_one] at hb
  linarith

end TetrominoDeposition.Mix
