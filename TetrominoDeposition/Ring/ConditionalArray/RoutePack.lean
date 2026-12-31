/-
Le Chen. Concatenating lifted connections without changing representatives. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Routing
public import TetrominoDeposition.Ring.ConditionalArray.JoinThree

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {L : ℕ} [NeZero L] {s t : Time} {n : Counts} {m : Cell.Bits} {j : ℕ}

/-- Endpoints are prescribed as integer lifts. The entire deterministic
interval covers representatives at either width. -/
def across (W : List (Letter L)) (h : ℝ) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)-L| ≤ L → |(y:ℝ)-L| ≤ L →
    ∃ q V, traceRing W x y q V ∧ h ≤ (q:ℝ)

def nearby (W : List (Letter L)) (d h : ℝ) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)-L| ≤ L → |(y:ℝ)-L| ≤ L → |(y:ℝ)-x| ≤ 2*d →
    ∃ q V, traceRing W x y q V ∧ h ≤ (q:ℝ)

omit [NeZero L] in
lemma chain_step {u w : List (Letter L)} {x y z q r : ℤ} {V U : Set ℤ}
    (he : traceRing u z y q V) (hl : traceRing w x z r U) :
    ∃ S, traceRing (u++w) x y (q+r) S := by
  obtain ⟨a,ha,_⟩ := he
  obtain ⟨b,hb,_⟩ := hl
  refine ⟨_,b++a,?_,rfl⟩
  rw [List.reverse_append,walk_append_iff]
  exact ⟨z,b,a,q,r,hb,ha,rfl,rfl⟩

lemma route_pack {d h : ℝ} (hn : regular n) (hst : s ≤ t)
    (hd : 2*(L:ℝ)/2^j + 1 ≤ 2*d)
    (hc : ∀ i < 2^j,
      nearby (sliceWord L n m (grid s t j i) (grid s t j (i+1))) d h) :
    across (sliceWord L n m s t) (2^j*h) := by
  intro x y hx hy
  obtain ⟨f,h₀,hk,hf,hstep⟩ := route_steps (show 0 < (2:ℕ)^j by positivity)
    (by simpa using hd : 2*(L:ℝ)/((2^j:ℕ):ℝ) + 1 ≤ 2*d) hx hy
  have aux (i : ℕ) (hi : i ≤ 2^j) :
      ∃ q V, traceRing (sliceWord L n m s (grid s t j i)) (f i) y q V ∧ i*h ≤ (q:ℝ) := by
    induction i with
    | zero =>
      rw [show grid s t j 0 = s by simp [grid],slice_self,h₀]
      exact ⟨0,{y},trace_nil.mpr ⟨rfl,rfl,rfl⟩,by simp⟩
    | succ i ih =>
      obtain ⟨q,_,hp,hq⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨r,_,ht,hr⟩ := hc i hi (f (i+1)) (f i) (hf _ hi)
        (hf _ (Nat.le_of_succ_le hi)) (hstep i hi)
      obtain ⟨V,hv⟩ := chain_step hp ht
      rw [slice_append L hn m (show s ≤ grid s t j i from le_self_add)
        (grid_mono s t j (Nat.le_succ i))]
      refine ⟨q+r,V,hv,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,Int.cast_add]
      exact add_le_add hq hr
  have he : grid s t j (2^j) = t := by
    rw [grid,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),
      add_tsub_cancel_of_le hst]
  simpa only [he,hk,Nat.cast_pow,Nat.cast_ofNat] using aux (2^j) le_rfl

end TetrominoDeposition.Ring.Passages
