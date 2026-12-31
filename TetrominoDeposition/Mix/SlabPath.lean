/-
Le Chen. A path that crosses k tested slabs in a row loses too much. This
is the deterministic step in the proof of E:mix-14, in sticky units. Book, Chapter 19, proof
of L:mix-a9.
-/
module

public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

/-- An optimal path over k + 1 slabs is a chain of optimal paths over the single slabs. -/
lemma slab_chain (hn : good (X.N ω)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∀ {e : ℝ} {x y : ℤ} {q : ℝ}, 0 ≤ e → X.HasScore e ((k + 1 : ℕ) * s) 0 x y ω q →
      ∃ (z : ℕ → ℤ) (c : ℕ → ℝ), z 0 = x ∧ z (k + 1) = y ∧
        (∀ j < k + 1, X.HasScore (e + (j:ℕ) * s) s 0 (z j) (z (j + 1)) ω (c j)) ∧
        q = ∑ j ∈ Finset.range (k + 1), c j := by
  induction k with
  | zero =>
    intro e x y q _ h
    refine ⟨fun j => if j = 0 then x else y, fun _ => q, by simp, by simp, fun j hj => ?_, by simp⟩
    obtain rfl : j = 0 := by omega
    simpa using h
  | succ k ih =>
    intro e x y q he h
    rw [show ((k + 1 + 1 : ℕ) : ℝ) * s = (k + 1 : ℕ) * s + s by push_cast; ring] at h
    have hp : 0 ≤ ((k + 1 : ℕ) : ℝ) * s := by positivity
    obtain ⟨w, b, c₁, h₁, h₂, rfl⟩ := h.cut hn he hp hs
    obtain ⟨z, c, z0, z1, hz, rfl⟩ := ih he h₁
    refine ⟨fun j => if j ≤ k + 1 then z j else y, fun j => if j ≤ k then c j else c₁,
      by simpa using z0, by simp, fun j hj => ?_, ?_⟩
    · beta_reduce
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h), ite_eq_left (Nat.lt_succ_iff.1 h)]
        exact hz j h
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega), z1]
        exact h₂
    · rw [Finset.sum_range_succ _ (k + 1), ite_eq_right (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

lemma chain_site_le (z : ℕ → ℤ) {i k : ℕ} (h : i ≤ k) :
    |(z i : ℝ)| ≤ |(z k : ℝ)| + ∑ j ∈ Finset.range k, |(z j : ℝ) - z (j + 1)| := by
  have h₁ := dist_le_Ico_sum_dist z h
  simp only [Int.dist_eq] at h₁
  have h₂ : ∑ j ∈ Finset.Ico i k, |(z j : ℝ) - z (j + 1)| ≤
      ∑ j ∈ Finset.range k, |(z j : ℝ) - z (j + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun _ _ _ => abs_nonneg _
  have h₃ := abs_sub_abs_le_abs_sub (z i : ℝ) (z k)
  linarith

/-- **The deterministic step.** The prefix, the k slabs in a row and the suffix all pass their
tests, and the whole path has excess at least -M A. The constants exclude this. -/
theorem slabs_false (hn : good (X.N ω)) {s t w A g M M' D δ η ε : ℝ} {k : ℕ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hA : 0 < A) (hk : 0 < k) (ε0 : 0 ≤ ε) (hε : ε ≤ η)
    (hε' : ε ≤ 1 / 16) (hkδ : 3 * M < k * δ) (hD : k * M' + 3 * M < D / 8)
    (h₁ : ∀ (x y : ℤ) (q : ℝ), X.HasScore 0 t 0 x y ω q → q - t * g ≤ M * A + ε * |(y:ℝ)| / A)
    (h₂ : ∀ j < k, ∀ (x y : ℤ) (q : ℝ), X.HasScore (t + (j:ℕ) * s) s 0 x y ω q →
      (|(y:ℝ)| ≤ D * A ^ 2 → q - s * g + η * |(x:ℝ) - y| / A ≤ -(δ * A)) ∧
        q - s * g + |(x:ℝ) - y| / (2 * A) ≤ M' * A + ε / k * |(y:ℝ)| / A)
    (h₃ : ∀ (x : ℤ) (q : ℝ), X.HasScore (t + k * s) w 0 x 0 ω q →
      q - w * g + |(x:ℝ)| / (4 * A) ≤ M * A)
    {x : ℤ} {q : ℝ} (hq : X.HasScore 0 (t + (k * s + w)) 0 x 0 ω q)
    (h₄ : -(M * A) ≤ q - (t + (k * s + w)) * g) : False := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hks : 0 ≤ ((k + 1 : ℕ) : ℝ) * s := by positivity
  obtain ⟨y, P, R, hP, hR, rfl⟩ := hq.cut hn le_rfl ht (add_nonneg hks hw)
  rw [zero_add] at hR
  obtain ⟨y', Q, L, hQ, hL, rfl⟩ := hR.cut hn ht hks hw
  obtain ⟨z, c, z0, z1, hz, rfl⟩ := slab_chain hn hs k ht hQ
  have b₁ := h₁ _ _ _ hP
  have b₃ := h₃ _ _ hL
  set Δ := ∑ j ∈ Finset.range (k + 1), |(z j : ℝ) - z (j + 1)|
  have hsum : ∑ j ∈ Finset.range (k + 1), (c j - s * g) =
      (∑ j ∈ Finset.range (k + 1), c j) - (k + 1 : ℕ) * s * g := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have k0 : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have a0 : 0 ≤ |(y':ℝ)| / A := by positivity
  have d0 : 0 ≤ Δ / A := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA.le
  have site (i : ℕ) (hi : i ≤ k + 1) : |(z i : ℝ)| / A ≤ |(y':ℝ)| / A + Δ / A := by
    rw [← add_div, ← z1]
    exact div_le_div_of_nonneg_right (chain_site_le z hi) hA.le
  have e₀ : ε * |(y:ℝ)| / A ≤ ε * (|(y':ℝ)| / A + Δ / A) := by
    rw [mul_div_assoc, ← z0]
    exact mul_le_mul_of_nonneg_left (site 0 (by omega)) ε0
  have e₃ : |(y':ℝ)| / (4 * A) = |(y':ℝ)| / A / 4 := by rw [div_div, mul_comm]
  rw [e₃] at b₃
  by_cases hc : ∀ j < k + 1, |(z (j + 1) : ℝ)| ≤ D * A ^ 2
  · have b₂ : ∑ j ∈ Finset.range (k + 1), (c j - s * g) ≤
        ∑ j ∈ Finset.range (k + 1), (-(δ * A) - η / A * |(z j : ℝ) - z (j + 1)|) :=
      Finset.sum_le_sum fun j hj => by
        have hj := Finset.mem_range.1 hj
        have := (h₂ j hj _ _ _ (hz j hj)).1 (hc j hj)
        rw [mul_div_right_comm] at this
        linarith
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc] at b₂
    have i₁ := mul_le_mul_of_nonneg_right hε d0
    have i₂ := mul_le_mul_of_nonneg_right hε' a0
    have i₃ := mul_lt_mul_of_pos_right hkδ hA
    linarith
  · push Not at hc
    obtain ⟨i, hi, hfar⟩ := hc
    have far : D * A < |(y':ℝ)| / A + Δ / A := by
      refine lt_of_lt_of_le ?_ (site (i + 1) (by omega))
      rw [lt_div_iff₀ hA]
      linarith
    have b₂ : ∑ j ∈ Finset.range (k + 1), (c j - s * g) ≤ ∑ j ∈ Finset.range (k + 1),
        (M' * A + ε / (k + 1 : ℕ) * (|(y':ℝ)| / A + Δ / A) -
          1 / (2 * A) * |(z j : ℝ) - z (j + 1)|) :=
      Finset.sum_le_sum fun j hj => by
        have hj := Finset.mem_range.1 hj
        have h := (h₂ j hj _ _ _ (hz j hj)).2
        have h' := mul_le_mul_of_nonneg_left (site (j + 1) (by omega))
          (div_nonneg ε0 k0.le)
        rw [mul_div_assoc] at h
        rw [one_div_mul_eq_div]
        linarith
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, one_div_mul_eq_div, mul_add, ← mul_assoc _ (ε / _),
      mul_div_cancel₀ _ k0.ne'] at b₂
    have e₄ : Δ / (2 * A) = Δ / A / 2 := by rw [div_div, mul_comm]
    rw [show ∑ j ∈ Finset.range (k + 1), |(z j : ℝ) - z (j + 1)| = Δ from rfl, e₄] at b₂
    have i₁ := mul_le_mul_of_nonneg_right hε' (add_nonneg a0 d0)
    have i₃ := mul_lt_mul_of_pos_right hD hA
    linarith

end TetrominoDeposition.Mix
