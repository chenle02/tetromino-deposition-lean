/-
Le Chen. T:sh-order. Locality of the combined failure tests. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GreedyScales

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal box isLocal_empty)
open AnchorTest (band)

variable {m L : ℕ} {h K : ℝ} {s₀ ℓ : Time} {i : ℤ} {E : ℕ → ℕ → Set ClockField}

/-- Give every short test the same spatial band before skipping slabs. -/
lemma greedy_small_local (hm : 1 ≤ m)
    (hE : ∀ q < m, ∀ j : ℕ, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) :
    ∀ q < m, ∀ j ≤ Nat.log 2 m, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) (m * (ℓ : ℝ))))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j) := by
  intro q hq j hj
  have hpow : 2^j ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
    (Nat.pow_log_le_self 2 (by omega))
  have hy : (2 : ℝ)^j * ℓ ≤ m * (ℓ : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) ℓ.2
  refine (hE q hq j).mono fun z r hr => ⟨?_,hr.2⟩
  exact le_trans hr.1 (mul_le_mul_of_nonneg_left (max_le_max le_rfl hy) (Nat.cast_nonneg L))

/-- A strip starting at depth r ≤ (L+1)k and extending no later than s₀
fits one test of size kℓ, enlarged by the fixed factor K. -/
private lemma greedy_box {k r p : ℕ} {F : Set ClockField}
    (hm : 1 ≤ m) (hh : h ≤ (ℓ : ℝ)) (hK : 2 * ((L : ℝ)+1) ≤ K)
    (hk : m ≤ k) (hr : r ≤ (L+1)*k)
    (hf : IsLocal (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) (k * (ℓ : ℝ))))
      (blockEnd s₀ ℓ r) (blockEnd s₀ ℓ p)) F) :
    IsLocal (box s₀ (K * (k * (ℓ : ℝ))).toNNReal i (K * (k * (ℓ : ℝ)))) F := by
  let Y := k * (ℓ : ℝ)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h₁ : h ≤ m * (ℓ : ℝ) := hh.trans (le_mul_of_one_le_left ℓ.2 (by exact_mod_cast hm))
  have h₂ : m * (ℓ : ℝ) ≤ Y :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ℓ.2
  have hW : max (h + m * (ℓ : ℝ)) Y ≤ 2 * Y := max_le
    (by linarith only [h₁,h₂]) (by linarith only [hY])
  have hwidth : (L : ℝ) * max (h + m * (ℓ : ℝ)) Y ≤ K * Y := by
    calc
      _ ≤ (L : ℝ) * (2 * Y) := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg L)
      _ = (2 * (L : ℝ)) * Y := by ring
      _ ≤ K * Y := mul_le_mul_of_nonneg_right (by linarith only [hK]) hY
  have hdepth : (r : Time) * ℓ ≤ (K * Y).toNNReal := by
    have hK₀ : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) L]
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (mul_nonneg hK₀ hY),
      NNReal.coe_mul,NNReal.coe_natCast]
    have hr' : (r : ℝ) ≤ ((L : ℝ)+1) * k := by exact_mod_cast hr
    calc
      _ ≤ ((L : ℝ)+1) * k * ℓ := mul_le_mul_of_nonneg_right hr' ℓ.2
      _ = ((L : ℝ)+1) * Y := mul_assoc _ _ _
      _ ≤ K * Y := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L]) hY
  refine hf.mono fun z t ht => ?_
  exact ⟨le_trans ht.1 hwidth, (tsub_le_tsub_left hdepth s₀).trans_lt ht.2.1,
    ht.2.2.trans tsub_le_self⟩

lemma greedy_local (hm : 1 ≤ m) (hh : h ≤ (ℓ : ℝ)) (hK : 2 * ((L : ℝ)+1) ≤ K)
    (hE : ∀ q < m, ∀ j : ℕ, IsLocal
      (strip (band i ((L : ℝ) * max (h + m * (ℓ : ℝ)) ((2 : ℝ)^j * ℓ)))
        (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) (e : ℕ) :
    IsLocal (box s₀ (K * greedyRadius m ℓ e).toNNReal i (K * greedyRadius m ℓ e))
      (greedyEvent E m e) := by
  cases e with
  | zero =>
    rw [greedyEvent,greedyRadius]
    exact greedy_box hm hh hK le_rfl le_rfl
      (allBad_local 0 (Nat.pow_log_le_self 2 (by omega)) (greedy_small_local hm hE))
  | succ j =>
    rw [greedyEvent,greedyRadius]
    split
    · next hbig =>
      refine IsLocal.iUnion fun q : Fin m => ?_
      have hr : q.val + L * 2^j ≤ (L+1) * 2^j := by
        rw [add_mul,one_mul,add_comm (L * 2^j)]
        exact Nat.add_le_add (q.isLt.le.trans hbig.le) le_rfl
      have hq := hE q.val q.isLt j
      have he : ((2^j : ℕ) : ℝ) = (2 : ℝ)^j := by norm_cast
      rw [← he] at hq ⊢
      exact greedy_box hm hh hK hbig.le hr hq
    · exact isLocal_empty _

end TetrominoDeposition.Sh.Contacts
