/- Le Chen. P:sh-chord B3. Reading all maximizing outputs from the stopped record. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.RestartInputs

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical Cell

namespace Partner

abbrev Outputs (s ρ : ℝ) (z : ℤ) := ↥(Icc z (z + (⌊ρ*s⌋₊ : ℤ)))

/-- The exact passage reward through a fast pair, tested on records. -/
def fast (a : Time) (s σ : ℝ) (y x q : ℤ) (r : Catalogue) : Prop :=
  (1-σ)*s ≤ (x : ℝ)-y ∧ probe (initialWindow a) x y q r ∧
    ¬ probe (initialWindow a) x y (q+1) r

lemma fast_meas (a : Time) (s σ : ℝ) (y x q : ℤ) :
    MeasurableSet {r | fast a s σ y x q r} :=
  (test_const _).inter ((probe_meas _ _ _ _).inter (probe_meas _ _ _ _).compl)

lemma fast_iff {n : Counts} (hn : good n) (m : Marks) (a : Time) (s σ : ℝ) (y x q : ℤ) :
    fast a s σ y x q (atCut a (n,m)) ↔
      (1-σ)*s ≤ (x : ℝ)-y ∧ passage n m 0 a x y = ↑q := by
  simp only [fast,atCut,past_probe hn.1 m (show (initialWindow a).val.2 ≤ a from le_rfl)]
  exact and_congr_right fun _ => exact_probe hn

/-- All outputs that have a fast input attaining the clipped maximum.
The record can have several maximizing pairs. -/
def best (a : Time) (v M s ρ σ b : ℝ) (z : ℤ) (y : Outputs s ρ z) : Set Catalogue :=
  {r | ∃ x q, fast a s σ y x q r ∧ -b ≤ ((q : ℝ)-s*v)/M ∧
    ∀ (j : Outputs s ρ z) i k, fast a s σ j i k r → ((k : ℝ)-s*v)/M ≤ ((q : ℝ)-s*v)/M}

lemma best_meas (a : Time) (v M s ρ σ b : ℝ) (z : ℤ) (y : Outputs s ρ z) :
    MeasurableSet (best a v M s ρ σ b z y) :=
  test_exists fun x => test_exists fun q => (fast_meas a s σ y x q).inter
    ((test_const (-b ≤ ((q:ℝ)-s*v)/M)).inter (test_forall fun j : Outputs s ρ z =>
      test_forall fun i => test_forall fun k =>
      test_imp (fast_meas a s σ j i k) (test_const (((k:ℝ)-s*v)/M ≤ ((q:ℝ)-s*v)/M))))

variable {n : Counts} {m : Marks} {a : Time} {v M s ρ σ b A : ℝ} {z : ℤ}

lemma best_iff (hn : good n) (hg : IsGreatest (offers n m a v M s ρ σ b z) A)
    (y : Outputs s ρ z) :
    atCut a (n,m) ∈ best a v M s ρ σ b z y ↔
      ∃ x q : ℤ, (1-σ)*s ≤ (x:ℝ)-(y:ℤ) ∧ passage n m 0 a x y = ↑q ∧
        A = ((q:ℝ)-s*v)/M := by
  constructor
  · rintro ⟨x,q,hx,hb,hm⟩
    obtain ⟨hx',hq⟩ := (fast_iff hn m a s σ y x q).mp hx
    refine ⟨x,q,hx',hq,le_antisymm ?_ (hg.2 (.inr ⟨y,y.2,x,q,hx',hq,rfl⟩))⟩
    rcases hg.1 with h|⟨j,hj,i,k,hi,hk,hA⟩
    · exact h.trans_le hb
    · exact hA.trans_le (hm ⟨j,hj⟩ i k ((fast_iff hn m a s σ j i k).mpr ⟨hi,hk⟩))
  · rintro ⟨x,q,hx,hq,hA⟩
    refine ⟨x,q,(fast_iff hn m a s σ y x q).mpr ⟨hx,hq⟩,
      (hg.2 (.inl rfl)).trans_eq hA,fun j i k h => ?_⟩
    obtain ⟨hi,hk⟩ := (fast_iff hn m a s σ j i k).mp h
    exact (hg.2 (.inr ⟨j,j.2,i,k,hi,hk,rfl⟩)).trans_eq hA

lemma best_exists (hn : good n) (hg : IsGreatest (offers n m a v M s ρ σ b z) A)
    (h : A ≠ -b) : ∃ y, atCut a (n,m) ∈ best a v M s ρ σ b z y := by
  rcases hg.1 with he|⟨y,hy,x,q,hx,hq,hA⟩
  · exact (h he).elim
  exact ⟨⟨y,hy⟩,(best_iff hn hg _).mpr ⟨x,q,hx,hq,hA⟩⟩

end Partner
end TetrominoDeposition.Sh.ChordEdge.Near
