/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/GroupPath.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.GroupChain
public import TetrominoDeposition.Sh.UprightInverse.Search.GroupTotals

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

/-- Read the successful intervals in increasing physical time. Only the
suffix from the last cut to T is used. Different bounds on the prefix,
suffix and lower tail are allowed. -/
lemma group_path_false {n : Counts} {v B δ η A Mp MpP Ms ML eps : ℝ}
    {k : ℕ} {u : ℕ → Time} {T : Time}
    (hn : good n) (hB : 0 < B) (he : 0 ≤ eps) (heη : eps ≤ η) (he4 : eps ≤ 1/4)
    (hc : 0 < 1/4 - 2*eps) (hk : 1 ≤ k) (hkδ : MpP + Ms - k*δ < -ML)
    (hA : MpP + Ms + k*Mp - (1/4-2*eps)*A < -ML)
    (hu : ∀ j < k, u j ≤ u (j+1)) (ht : u k ≤ T)
    (hpre : ∀ y : ℤ, run (3/4) n full 0 0 (u 0) y - (u 0:ℝ)*v ≤
      MpP * B + eps * |(y:ℝ)| / B)
    (hlow : -(ML * B) ≤ run (3/4) n full 0 0 T 0 - (T:ℝ)*v)
    (hsuf : ∀ (x : ℤ) (q : ℝ), best (3/4) n full (u k) T x 0 = ↑q →
      q - ((T:ℝ) - u k)*v ≤ Ms * B - |(x:ℝ)| / (4 * B))
    (hblk : ∀ j < k, ∀ (x y : ℤ) (q : ℝ), best (3/4) n full (u j) (u (j+1)) x y = ↑q →
      (|(y:ℝ)| ≤ A*B^2 →
        q - ((u (j+1):ℝ) - u j)*v + η * |(x:ℝ) - y| / B ≤ -δ * B) ∧
      q - ((u (j+1):ℝ) - u j)*v ≤
        Mp * B + eps * |(y:ℝ)| / (k * B) - |(x:ℝ) - y| / (2 * B)) :
    False := by
  obtain ⟨y,hy⟩ := group_cut hn ht 0
  obtain ⟨z,hz,hstep⟩ := group_chain hn hu y
  subst y
  let x := fun j => (z j : ℝ)
  let f := fun j => run (3/4) n full 0 0 (u j) (z j) - (u j:ℝ)*v
  refine group_sum_false x f hB he heη he4 hc hk hkδ hA (hpre (z 0)) hlow ?_ ?_
  · have heq : run (3/4) n full 0 0 T 0 - (T:ℝ)*v - f k =
        (run (3/4) n full 0 0 T 0 - run (3/4) n full 0 0 (u k) (z k)) - ((T:ℝ) - u k)*v := by
      dsimp only [f]
      ring
    rw [heq]
    exact hsuf _ _ hy
  · intro j hj
    have heq : f (j+1) - f j =
        (run (3/4) n full 0 0 (u (j+1)) (z (j+1)) - run (3/4) n full 0 0 (u j) (z j)) -
          ((u (j+1):ℝ) - u j)*v := by
      dsimp only [f]
      ring
    rw [heq]
    exact hblk j hj _ _ _ (hstep j hj)

end TetrominoDeposition.Sh.Upright.Inverse.Search
