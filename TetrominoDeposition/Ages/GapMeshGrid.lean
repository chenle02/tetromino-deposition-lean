/-
Le Chen. Identify the slope on the mesh by its value on the whole dyadic interval. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapMeshAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Graphical

lemma mesh_grid {J n : ℕ} {b Q η ε W : ℝ} {P : Profile ℝ} (hJ : J ≤ n)
    (hb : 0 < b) (hη : 0 < η) (he : 2*Q^2*η ≤ ε/2) (hQ : (2:ℝ)^J ≤ Q)
    (hW : (2:ℝ)^(n-J) ≤ W) (hp : P 0 = 0)
    (ha : ∀ k : ℤ, |(k:ℝ)| ≤ Q →
      |gapIncrement b (n-J) (k*2^(n-J)) P -
        gapIncrement b (n-J) (k*2^(n-J)+2^(n-J)) P| ≤ η)
    (q : ℤ) (hq : |(q:ℝ)| ≤ Q) :
    let j := q*2^(n-J)
    |P j - gapSlope b n P * (j:ℝ) * b| ≤ ε/2 * (W*b) := by
  let p := fun k : ℤ => P (k*2^(n-J))
  let g := fun k : ℤ => gapIncrement b (n-J) (k*2^(n-J)) P
  let V := b*(2:ℝ)^(n-J)
  have hV : 0 < V := by unfold V; positivity
  have hd (k : ℤ) : p (k+1) - p k = V*g k := by
    unfold p g gapIncrement
    rw [add_mul,one_mul,mul_div_cancel₀ _ hV.ne']
  have hg (k : ℤ) (hk : |(k:ℝ)| ≤ Q) : |g (k+1) - g k| ≤ η := by
    unfold g
    rw [add_mul,one_mul,abs_sub_comm]
    exact ha k hk
  have hZ : (2:ℤ)^J * 2^(n-J) = 2^n := by rw [← pow_add,Nat.add_sub_of_le hJ]
  have hR : (2:ℝ)^J * 2^(n-J) = 2^n := by rw [← pow_add,Nat.add_sub_of_le hJ]
  have hs : p (2^J) = ((2^J:ℤ):ℝ)*V*gapSlope b n P := by
    unfold p V gapSlope
    rw [hZ]
    push_cast
    rw [← hR]
    field_simp
  have hm : 0 < ((2^J:ℤ):ℝ) := by positivity
  have hM : |((2^J:ℤ):ℝ)| ≤ Q := by rw [abs_of_pos hm]; push_cast; exact hQ
  have ht := mesh_affine hV (lt_of_lt_of_le (by positivity) hQ) hη
    (show p 0 = 0 by simpa only [p,zero_mul] using hp) hd hg (2^J) hm hM hs q hq
  have hid : (q:ℝ)*V*gapSlope b n P = gapSlope b n P * ((q*2^(n-J):ℤ):ℝ) * b := by
    unfold V
    push_cast
    ring
  rw [hid] at ht
  have hv : V ≤ W*b := by
    rw [mul_comm W]
    exact mul_le_mul_of_nonneg_left hW hb.le
  exact ht.trans (mul_le_mul he hv hV.le (le_trans (by positivity) he))

end TetrominoDeposition.Ages.Diagram
