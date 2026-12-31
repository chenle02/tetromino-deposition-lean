/-
Le Chen. Joins, stage J2 step 7 (c): gluing the chain. Book, Chapter 16 (L:tt-join: links
between successive levels on either side and the central link).

Routes over consecutive intervals glue by `join_route`, and their costs
v·(duration) − weight add (`join_cost`, `chain_route`). On the side of the first end the
grid times increase from level J to level 0, on the side of the second end from level 0
to level J (`up_times_mono`, `down_times_mono`), so either side is a chain.
-/
module

public import TetrominoDeposition.Ring.Join.Ends
public import TetrominoDeposition.Ring.Join.Grids

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- Two routes over consecutive intervals glue, and their costs add. -/
lemma join_cost {n : Counts} {b : Marks} {v : ℝ} {s r t : Time} {x y z : ℤ} {K₁ K₂ : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t)
    (later : ∃ cs d, Route n b r y (Ioc r t) cs z d ∧ v * ((t : ℝ) - r) - d ≤ K₁)
    (earlier : ∃ cs e, Route n b s z (Ioc s r) cs x e ∧ v * ((r : ℝ) - s) - e ≤ K₂) :
    ∃ cs q, Route n b s y (Ioc s t) cs x q ∧ v * ((t : ℝ) - s) - q ≤ K₁ + K₂ := by
  obtain ⟨l, d, hl, hd⟩ := later
  obtain ⟨e, a, he, ha⟩ := earlier
  refine ⟨l ++ e, a + d, join_route hsr hrt hl he, ?_⟩
  push_cast
  linarith

/-- A chain of L links with increasing times τ 0 ≤ … ≤ τ L, the link i a route over
(τ i, τ (i+1)] from z (i+1) to z i of cost ≤ K i, glues to one route over (τ 0, τ L]
from z L to z 0 of cost ≤ Σ_{i<L} K i. -/
lemma chain_route {n : Counts} {b : Marks} {v : ℝ} (τ : ℕ → Time) (z : ℕ → ℤ) (K : ℕ → ℝ) :
    ∀ L : ℕ, (∀ i < L, τ i ≤ τ (i + 1)) →
      (∀ i < L, ∃ cs q, Route n b (τ i) (z (i + 1)) (Ioc (τ i) (τ (i + 1))) cs (z i) q ∧
        v * ((τ (i + 1) : ℝ) - τ i) - q ≤ K i) →
      τ 0 ≤ τ L ∧ ∃ cs q, Route n b (τ 0) (z L) (Ioc (τ 0) (τ L)) cs (z 0) q ∧
        v * ((τ L : ℝ) - τ 0) - q ≤ ∑ i ∈ Finset.range L, K i := by
  intro L
  induction L with
  | zero =>
    intro _ _
    refine ⟨le_rfl, [], 0, Route.stop fun u hu => absurd (hu.1.trans_le hu.2) (lt_irrefl _), ?_⟩
    simp
  | succ L ih =>
    intro hτ hl
    obtain ⟨h0, ih'⟩ := ih (fun i hi => hτ i (by omega)) (fun i hi => hl i (by omega))
    have hL := hτ L (by omega)
    refine ⟨h0.trans hL, ?_⟩
    obtain ⟨cs, q, hr, hq⟩ := join_cost h0 hL (hl L (by omega)) ih'
    exact ⟨cs, q, hr, by rw [Finset.sum_range_succ]; linarith⟩

lemma levelLen_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < levelLen t j :=
  div_pos (div_pos ht (by norm_num)) (by positivity)

/-- The side of the first end: the grid time of level J − i increases with i. -/
lemma up_times_mono {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) {J i : ℕ} (hi : i < J) :
    gridUp (levelLen t (J - i)) a ≤ gridUp (levelLen t (J - (i + 1))) a := by
  have e : J - i = (J - (i + 1)) + 1 := by omega
  have hh := levelLen_pos ht (J - (i + 1))
  rw [e, levelLen_succ]
  linarith [(up_gap hh ha).1]

/-- The side of the second end: the grid time of level i increases with i. -/
lemma down_times_mono {t b : ℝ} (ht : 0 < t) (i : ℕ) :
    gridDown (levelLen t i) b ≤ gridDown (levelLen t (i + 1)) b := by
  have hh := levelLen_pos ht i
  rw [levelLen_succ]
  linarith [(down_gap (b := b) hh).1]

end TetrominoDeposition.Ring.Join
