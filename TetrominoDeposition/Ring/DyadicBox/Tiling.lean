/-
Le Chen. An aligned subinterval uses at most two dyadic cells per level. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Box

private lemma short_tile (F : ℕ → ℕ → ℝ → Prop) (n : ℕ) {e : ℝ} (he : 0 ≤ e)
    (empty : ∀ i ≤ n, F i i 0) (raise : ∀ i j u v, u ≤ v → F i j u → F i j v)
    (unit : ∀ i < n, F i (i+1) e) (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) (hu : j ≤ i+1) :
    F i j e := by
  rcases h.eq_or_lt with h|h
  · subst j
    exact raise i i 0 e he (empty i hj)
  · have eq : j = i+1 := by omega
    rw [eq]
    exact unit i (h.trans_le hj)

/-- Round left up and right down. Only an empty interval can have its
rounded endpoints out of order. -/
private lemma tile_edges (F : ℕ → ℕ → ℝ → Prop) (n : ℕ) {A e : ℝ} (ha : 0 ≤ A) (he : 0 ≤ e)
    (empty : ∀ i ≤ n*2, F i i 0) (raise : ∀ i j u v, u ≤ v → F i j u → F i j v)
    (merge : ∀ i j l u v, i ≤ j → j ≤ l → l ≤ n*2 → F i j u → F j l v → F i l (u+v))
    (unit : ∀ i < n*2, F i (i+1) e)
    (even : ∀ i j : ℕ, i ≤ j → j ≤ n → F (i*2) (j*2) A)
    (p q : ℕ) (hp : p ≤ q) (hq : q ≤ n*2) : F p q (A + 2*e) := by
  rcases hp.eq_or_lt with hp|hp
  · subst q
    exact raise p p 0 _ (add_nonneg ha (mul_nonneg zero_le_two he)) (empty p hq)
  let i := (p+1)/2
  let j := q/2
  have hl : p ≤ i*2 := by omega
  have hm : i ≤ j := by omega
  have hr : j*2 ≤ q := by omega
  have left := short_tile F (n*2) he empty raise unit p (i*2) hl (by omega) (by omega)
  have mid := even i j hm (by omega)
  have right := short_tile F (n*2) he empty raise unit (j*2) q hr hq (by omega)
  have tail := merge (i*2) (j*2) q A e (by omega) hr hq mid right
  rw [two_mul,← add_assoc,add_comm A e,add_assoc]
  exact merge p (i*2) q e (A+e) hl (by omega) hq left tail

lemma tile (F : ℕ → ℕ → ℝ → Prop) (k : ℕ) (E : ℕ → ℝ) (hE : ∀ j ≤ k, 0 ≤ E j)
    (empty : ∀ i ≤ 2^k, F i i 0) (raise : ∀ i j u v, u ≤ v → F i j u → F i j v)
    (merge : ∀ i j l u v, i ≤ j → j ≤ l → l ≤ 2^k → F i j u → F j l v → F i l (u+v))
    (cell : ∀ j ≤ k, ∀ i < 2^j, F (i*2^(k-j)) ((i+1)*2^(k-j)) (E j))
    (p q : ℕ) (hp : p ≤ q) (hq : q ≤ 2^k) :
    F p q (2 * ∑ j ∈ Finset.range (k+1), E j) := by
  induction k generalizing F p q with
  | zero =>
    have he := hE 0 le_rfl
    have one : ∀ i < 2^0, F i (i+1) (E 0) := by
      simpa only [Nat.sub_self,pow_zero,mul_one] using cell 0 le_rfl
    have h := short_tile F (2^0) he empty raise one p q hp hq (by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,two_mul]
    exact raise p q _ _ (le_add_of_nonneg_right he) h
  | succ k ih =>
    have one : ∀ i < 2^k*2, F i (i+1) (E (k+1)) := by
      simpa only [Nat.sub_self,pow_zero,mul_one,pow_succ] using cell (k+1) le_rfl
    rw [pow_succ] at empty merge hq
    have he : ∀ j ≤ k, 0 ≤ E j := fun j hj => hE j (Nat.le_succ_of_le hj)
    rw [Finset.sum_range_succ,mul_add]
    refine tile_edges F (2^k) (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      (hE (k+1) le_rfl) empty raise merge one ?_ p q hp hq
    let G := fun i j : ℕ => F (i*2) (j*2)
    intro p' q' hp' hq'
    refine ih G he ?_ ?_ ?_ ?_ p' q' hp' hq'
    · exact fun i hi => empty (i*2) (by omega)
    · exact fun i j => raise (i*2) (j*2)
    · exact fun i j l u v hij hjl hl =>
        merge (i*2) (j*2) (l*2) u v (by omega) (by omega) (by omega)
    · intro j hj i hi
      have hs : k+1-j = k-j+1 := by omega
      simpa only [G,hs,pow_succ,mul_assoc] using cell j (Nat.le_succ_of_le hj) i hi

end TetrominoDeposition.Ring.Box
