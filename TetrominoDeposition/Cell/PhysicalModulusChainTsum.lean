/-
Le Chen. B09 countable label-chain sum bound for nonnegative extended-real factors with
uniformly bounded row sums, and bridge to Finset.range products.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

noncomputable def lblFinConsEquiv (m : ℕ) : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma tsum_finCons (m : ℕ) (F : (Fin (m + 1) → ℤ) → ℝ≥0∞) :
    (∑' v : Fin (m + 1) → ℤ, F v) =
      ∑' (k : ℤ) (w : Fin m → ℤ), F (Fin.cons k w) := by
  have he := (lblFinConsEquiv m).tsum_eq F
  calc (∑' v : Fin (m + 1) → ℤ, F v)
      = ∑' p : ℤ × (Fin m → ℤ), F (Fin.cons p.1 p.2) := he.symm
    _ = ∑' (k : ℤ) (w : Fin m → ℤ), F (Fin.cons k w) :=
        tsum_prod (f := fun (k : ℤ) (w : Fin m → ℤ) => F (Fin.cons k w))

noncomputable def cprod (f : ℕ → ℤ → ℤ → ℝ≥0∞) : (m : ℕ) → ℤ → (Fin m → ℤ) → ℝ≥0∞
  | 0, _, _ => 1
  | m + 1, prev, v => f 0 prev (v 0) * cprod (fun j => f (j + 1)) m (v 0) (fun i : Fin m => v i.succ)

def vfun {m : ℕ} (v : Fin m → ℤ) (j : ℕ) : ℤ :=
  if h : j < m then v ⟨j, h⟩ else 0

lemma vfun_lt {m : ℕ} (v : Fin m → ℤ) {j : ℕ} (hj : j < m) :
    vfun v j = v ⟨j, hj⟩ := by
  simp only [vfun, dite_eq_left hj]

def pseq (prev : ℤ) {m : ℕ} (v : Fin m → ℤ) (j : ℕ) : ℤ :=
  match j with
  | 0 => prev
  | i + 1 => vfun v i

lemma pseq_zero (prev : ℤ) {m : ℕ} (v : Fin m → ℤ) : pseq prev v 0 = prev := rfl

lemma pseq_succ (prev : ℤ) {m : ℕ} (v : Fin m → ℤ) (i : ℕ) :
    pseq prev v (i + 1) = vfun v i := rfl

lemma vfun_tail_lt {m : ℕ} (v : Fin (m + 1) → ℤ) {i : ℕ} (hi : i < m) :
    vfun (fun j : Fin m => v j.succ) i = vfun v (i + 1) := by
  rw [vfun_lt _ hi, vfun_lt v (by omega : i + 1 < m + 1)]
  exact congrArg v (Fin.ext rfl)

lemma cprod_bridge (f : ℕ → ℤ → ℤ → ℝ≥0∞) (m : ℕ) (prev : ℤ) (v : Fin m → ℤ) :
    cprod f m prev v =
      ∏ j ∈ Finset.range m, f j (pseq prev v j) (vfun v j) := by
  induction m generalizing f prev with
  | zero => simp [cprod]
  | succ m ih =>
      have hv0 : v 0 = vfun v 0 := vfun_lt v (by omega : 0 < m + 1)
      have htail_eq :
          cprod (fun j => f (j + 1)) m (v 0) (fun j : Fin m => v j.succ) =
          ∏ k ∈ Finset.range m, f (k + 1) (pseq prev v (k + 1)) (vfun v (k + 1)) := by
        rw [ih (f := fun j => f (j + 1)) (prev := v 0) (v := fun j : Fin m => v j.succ)]
        apply Finset.prod_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have hp_eq : pseq (v 0) (fun j : Fin m => v j.succ) k =
            pseq prev v (k + 1) := by
          cases k with
          | zero =>
              simp only [pseq_zero, pseq_succ]
              exact hv0
          | succ i =>
              have hi : i < m := by omega
              simp only [pseq_succ]
              exact vfun_tail_lt v hi
        rw [hp_eq, vfun_tail_lt v hkm]
      calc cprod f (m + 1) prev v
          = f 0 prev (v 0) * cprod (fun j => f (j + 1)) m (v 0) (fun j : Fin m => v j.succ) := by
              simp only [cprod]
        _ = f 0 prev (v 0) * (∏ k ∈ Finset.range m, f (k + 1) (pseq prev v (k + 1)) (vfun v (k + 1))) := by
              rw [htail_eq]
        _ = ∏ j ∈ Finset.range (m + 1), f j (pseq prev v j) (vfun v j) := by
              have hsplit := Finset.prod_range_succ'
                (fun j => f j (pseq prev v j) (vfun v j)) m
              rw [pseq_zero, ← hv0] at hsplit
              rw [hsplit]
              exact mul_comm _ _

lemma chainT_le (m : ℕ) (f : ℕ → ℤ → ℤ → ℝ≥0∞) (a : ℝ≥0∞)
    (hrow : ∀ j (k : ℤ), ∑' (b : ℤ), f j k b ≤ a) (prev : ℤ) :
    (∑' v : Fin m → ℤ, cprod f m prev v) ≤ a ^ m := by
  induction m generalizing f prev hrow with
  | zero =>
      simp only [cprod, pow_zero]
      exact le_of_eq (tsum_eq_single (L := SummationFilter.unconditional (Fin 0 → ℤ)) (f := fun _ : Fin 0 → ℤ => (1 : ℝ≥0∞))
        (fun i : Fin 0 => i.elim0) (fun b hb => (hb (Subsingleton.elim b _)).elim))
  | succ m ih =>
      rw [tsum_finCons]
      have hstep : ∀ (k : ℤ) (w : Fin m → ℤ),
          cprod f (m + 1) prev (Fin.cons k w) =
            f 0 prev k * cprod (fun j => f (j + 1)) m k w := by
        intro k w
        simp only [cprod, Fin.cons_zero, Fin.cons_succ]
      simp_rw [hstep, ENNReal.tsum_mul_left]
      calc (∑' k : ℤ, f 0 prev k * ∑' w : Fin m → ℤ, cprod (fun j => f (j + 1)) m k w)
          ≤ ∑' k : ℤ, f 0 prev k * a ^ m := by
            apply tsum_le_tsum
            intro k
            exact mul_le_mul' le_rfl (ih (f := fun j => f (j + 1))
              (hrow := fun j k' => hrow (j + 1) k') (prev := k))
        _ = (∑' k : ℤ, f 0 prev k) * a ^ m := ENNReal.tsum_mul_right
        _ ≤ a * a ^ m := mul_le_mul' (hrow 0 prev) le_rfl
        _ = a ^ (m + 1) := by rw [pow_succ]; exact mul_comm _ _

end PhysicalModulus

end TetrominoDeposition.Cell
