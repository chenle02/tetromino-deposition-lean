/-
Le Chen. A backward search over disjoint blocks of time. The blocks are
counted from the last one. The first good block found is independent of everything before it,
so a bound for the past that fails with probability at most ρ at each deterministic time fails
with probability at most ρ at the block found. Book, Chapter 19, proof of E:mix-14.
-/
module

public import TetrominoDeposition.Mix.SlabTested

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma reads_none {Y : S → ClockField} {G : ℕ → Set S} (n : ℕ) (h : ∀ i < n, X.Reads Y (G i)) :
    X.Reads Y {ω | ∀ i < n, ω ∉ G i} := by
  induction n with
  | zero => exact ⟨univ, MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have e : {ω | ∀ i < n + 1, ω ∉ G i} = {ω | ∀ i < n, ω ∉ G i} ∩ (G n)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), h n (Or.inr rfl)⟩,
        fun h i hi => hi.elim (h.1 i) fun e => e ▸ h.2⟩
    rw [e]
    exact (ih fun i hi => h i (hi.trans (Nat.lt_succ_self n))).inter
      (h n (Nat.lt_succ_self n)).compl

/-- G n is a good block n, which ends at r n and starts at r (n+1); Q n is the bound for the past
at r (n+1). -/
theorem search {r : ℕ → ℝ} {G Q : ℕ → Set S} {γ ρ : ℝ} (hγ1 : γ ≤ 1) (hρ : 0 ≤ ρ) (m : ℕ)
    (past : ∀ n < m, X.Reads (X.past (r n)) (G n))
    (fut : ∀ n < m, ∀ i < n, X.Reads (X.future (r n)) (G i))
    (fut' : ∀ n < m, ∀ i ≤ n, X.Reads (X.future (r (n+1))) (G i))
    (pre : ∀ n < m, X.Reads (X.past (r (n+1))) (Q n))
    (hG : ∀ n < m, γ ≤ X.law.real (G n)) (hQ : ∀ n < m, X.law.real (Q n)ᶜ ≤ ρ) :
    X.law.real {ω | ∀ n < m, ω ∈ G n → ω ∉ Q n} ≤ (1 - γ) ^ m + ρ := by
  let N := fun n : ℕ => {ω | ∀ i < n, ω ∉ G i}
  let U := fun n : ℕ => {ω | ω ∉ N n ∧ ∀ i < n, ω ∈ G i → ω ∉ Q i}
  have key : ∀ n ≤ m, X.law.real (N n) ≤ (1 - γ) ^ n ∧
      X.law.real (U n) + ρ * X.law.real (N n) ≤ ρ := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : N 0 = univ := by simp [N]
      have h1 : U 0 = ∅ := by simp [U, h0]
      rw [h0, h1, measureReal_empty, probReal_univ, pow_zero]
      exact ⟨le_rfl, by linarith⟩
    | succ n ih =>
      intro hn
      have hn' : n < m := hn
      obtain ⟨i₁, i₂⟩ := ih hn'.le
      have eN : N (n+1) = (G n)ᶜ ∩ N n := by
        ext ω
        simp only [N, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun h => ⟨h n (Or.inr rfl), fun i hi => h i (Or.inl hi)⟩,
          fun h i hi => hi.elim (h.2 i) fun e => e ▸ h.1⟩
      have rN : X.Reads (X.future (r n)) (N n) := reads_none X n fun i hi => fut n hn' i hi
      have rN' : X.Reads (X.future (r (n+1))) (N n) :=
        reads_none X n fun i hi => fut' n hn' i hi.le
      have mG : NullMeasurableSet (G n) X.law :=
        (past n hn').nullSet (X.clock_cut Speed.lineInput (r n)).1
      have p₁ : X.law.real (N (n+1)) = (1 - X.law.real (G n)) * X.law.real (N n) := by
        rw [eN, past_future_indep X (past n hn').compl rN, probReal_compl_eq_one_sub₀ mG]
      have p₂ : X.law.real (G n ∩ N n) = X.law.real (G n) * X.law.real (N n) :=
        past_future_indep X (past n hn') rN
      have p₃ : X.law.real ((Q n)ᶜ ∩ (G n ∩ N n)) = X.law.real (Q n)ᶜ * X.law.real (G n ∩ N n) :=
        past_future_indep X (pre n hn').compl ((fut' n hn' n le_rfl).inter rN')
      have n0 : 0 ≤ X.law.real (N n) := measureReal_nonneg
      constructor
      · rw [p₁, pow_succ']
        exact mul_le_mul (by linarith [hG n hn']) i₁ n0 (by linarith)
      have sub : U (n+1) ⊆ U n ∪ ((Q n)ᶜ ∩ (G n ∩ N n)) := by
        rintro ω ⟨h₁, h₂⟩
        by_cases h : ω ∈ N n
        · right
          have g : ω ∈ G n := by
            by_contra g
            exact h₁ (eN ▸ ⟨g, h⟩)
          exact ⟨h₂ n (Nat.lt_succ_self n) g, g, h⟩
        · exact Or.inl ⟨h, fun i hi => h₂ i (hi.trans (Nat.lt_succ_self n))⟩
      have b := (measureReal_mono (μ := X.law) sub).trans (measureReal_union_le _ _)
      rw [p₃, p₂] at b
      have c := mul_le_mul_of_nonneg_right (hQ n hn')
        (mul_nonneg (measureReal_nonneg (μ := X.law) (s := G n)) n0)
      rw [p₁]
      linarith
  obtain ⟨k₁, k₂⟩ := key m le_rfl
  have sub : {ω | ∀ n < m, ω ∈ G n → ω ∉ Q n} ⊆ N m ∪ U m := fun ω h => by
    by_cases hN : ω ∈ N m
    · exact Or.inl hN
    · exact Or.inr ⟨hN, h⟩
  have b := (measureReal_mono (μ := X.law) sub).trans (measureReal_union_le _ _)
  have := mul_nonneg hρ (measureReal_nonneg (μ := X.law) (s := N m))
  linarith

/-- k tested slabs in a row, by independence. -/
lemma slabs_prob {s t p : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (T : ℤ → ℤ → ℝ → Prop)
    (h : p ≤ X.law.real (tested X 0 s T)) (k : ℕ) :
    X.Reads (X.past (t + k * s)) {ω | ∀ j < k, ω ∈ tested X (t + (j:ℕ) * s) s T} ∧
      p ^ k ≤ X.law.real {ω | ∀ j < k, ω ∈ tested X (t + (j:ℕ) * s) s T} := by
  have rd (k n : ℕ) (hkn : k ≤ n) :
      X.Reads (X.past (t + n * s)) {ω | ∀ j < k, ω ∈ tested X (t + (j:ℕ) * s) s T} := by
    have := reads_none X (G := fun j => (tested X (t + (j:ℕ) * s) s T)ᶜ) k fun j hj =>
      (tested_past X (t := t + n * s) (by positivity) hs (by
        have : ((j:ℝ) + 1) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hj).trans hkn
        nlinarith) T).compl
    simpa only [mem_compl_iff, not_not] using this
  refine ⟨rd k k le_rfl, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have e : {ω | ∀ j < k + 1, ω ∈ tested X (t + (j:ℕ) * s) s T} =
        {ω | ∀ j < k, ω ∈ tested X (t + (j:ℕ) * s) s T} ∩ tested X (t + k * s) s T := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), h k (Or.inr rfl)⟩,
        fun h i hi => hi.elim (h.1 i) fun e => e ▸ h.2⟩
    have h0 : 0 ≤ t + k * s := by positivity
    rw [e, past_future_indep X (rd k k le_rfl) (tested_future X h0 le_rfl hs T),
      (tested_law X h0 hs T).2, pow_succ]
    exact mul_le_mul ih h hp measureReal_nonneg

end TetrominoDeposition.Mix
