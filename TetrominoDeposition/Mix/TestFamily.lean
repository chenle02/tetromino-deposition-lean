/-
Le Chen. Families of local tests that pay for themselves, in the form
that `FailedTests` takes, but on the marked clocks. Families are joined, and a finite mesh of
tests with radii 2^e D is placed at the dyadic radii. Book, Chapter 19, L:mix-a19 ("Finding
the slab and paying for the tests").
-/
module

public import TetrominoDeposition.Mix.SlabToolsTarget
public import TetrominoDeposition.Mix.SlabTestsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {om h ρ K c₀ : ℝ} {r : Time} {n : ℕ}
  {Q Q' : ℤ → S → Prop}

/-- A family of local tests at the dyadic radii which gives Q at every site where none fails. The
numbers are those of `FailedTests`. -/
def Tests (X : Diagram S) (om h : ℝ) (r : Time) (ρ K c₀ : ℝ) (n : ℕ) (Q : ℤ → S → Prop) : Prop :=
  ∃ (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time) (G : ℕ → ι → ℤ → Set ClockField),
    (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L ∧ v j ≤ r) ∧
    (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) ∧
    (∀ L j i, IsLocal (strip (closeSites i ((2 ^ L : Time) : ℝ))
      (X.physical (r - v j - 2 ^ L : Time)) (X.physical (r - v j : Time))) (G L j i)) ∧
    (∀ L, ∀ j ∈ I L, ∀ i, X.law.real {ω | clocksOf X.N X.B ω ∈ G L j i} ≤
      K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) ∧
    ∀ᵐ ω ∂X.law, ∀ k : ℤ,
      (∀ L, ∀ j ∈ I L, clocksOf X.N X.B ω ∉ G L j (k + x j)) → Q k ω

lemma Tests.imp (hT : Tests X om h r ρ K c₀ n Q) (H : ∀ᵐ ω ∂X.law, ∀ k, Q k ω → Q' k ω) :
    Tests X om h r ρ K c₀ n Q' := by
  obtain ⟨ι,I,x,v,G,h1,h2,h3,h4,h5⟩ := hT
  refine ⟨ι,I,x,v,G,h1,h2,h3,h4,?_⟩
  filter_upwards [h5, H] with ω a b k hk
  exact b k (a k hk)

/-- Two families together. -/
lemma Tests.and {ρ' K' c₀' : ℝ} {n' : ℕ} (hh : 0 ≤ h) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (a : Tests X om h r ρ K c₀ n Q) (b : Tests X om h r ρ' K' c₀' n' Q') :
    Tests X om h r (min ρ ρ') (K + K') (min c₀ c₀') (n + n') fun k ω => Q k ω ∧ Q' k ω := by
  obtain ⟨ι,I,x,v,G,h1,h2,h3,h4,h5⟩ := a
  obtain ⟨ι',I',x',v',G',k1,k2,k3,k4,k5⟩ := b
  have one (L : ℕ) : (1:ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
  have price {k c c' : ℝ} {p : ℝ} {A : ℝ} (hA : p ≤ k * Real.exp (-c * A)) (hk : 0 ≤ k)
      (hkk : k ≤ K + K') (hc : c' ≤ c) (h0 : 0 ≤ A) : p ≤ (K + K') * Real.exp (-c' * A) := by
    refine hA.trans (mul_le_mul hkk (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hk.trans hkk))
    nlinarith
  refine ⟨ι ⊕ ι',fun L => (I L).disjSum (I' L),Sum.elim x x',Sum.elim v v',
    fun L => Sum.elim (G L) (G' L),?_,fun L => ?_,?_,?_,?_⟩
  · rintro L (j | j) hj
    · obtain ⟨a,b⟩ := h1 L j (by simpa using hj)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hh).trans a,b⟩
    · obtain ⟨a,b⟩ := k1 L j (by simpa using hj)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hh).trans a,b⟩
  · rw [Finset.card_disjSum]
    push_cast
    have e1 : ((2:ℝ) ^ L) ^ n ≤ (2 ^ L) ^ (n + n') := pow_le_pow_right₀ (one L) (by omega)
    have e2 : ((2:ℝ) ^ L) ^ n' ≤ (2 ^ L) ^ (n + n') := pow_le_pow_right₀ (one L) (by omega)
    have g1 := (h2 L).trans (mul_le_mul_of_nonneg_left e1 hK)
    have g2 := (k2 L).trans (mul_le_mul_of_nonneg_left e2 hK')
    linarith
  · rintro L (j | j) i
    · exact h3 L j i
    · exact k3 L j i
  · rintro L (j | j) hj i
    · exact price (h4 L j (by simpa using hj) i) hK (by linarith) (min_le_left _ _)
        (by positivity)
    · exact price (k4 L j (by simpa using hj) i) hK' (by linarith) (min_le_right _ _)
        (by positivity)
  · filter_upwards [h5, k5] with ω a b k hk
    exact ⟨a k fun L j hj => hk L (.inl j) (by simpa using hj),
      b k fun L j hj => hk L (.inr j) (by simpa using hj)⟩

/-- The next power of two is at most twice as large. -/
lemma next_scale {D : ℝ} (hD : 1 ≤ D) : ∃ L : ℕ, D ≤ 2 ^ L ∧ (2:ℝ) ^ L ≤ 2 * D := by
  obtain ⟨m,h1,h2⟩ := exists_nat_pow_near hD one_lt_two
  exact ⟨m+1,h2.le,by rw [pow_succ]; linarith⟩

/-- A larger box in the strip. -/
lemma slab_strip_box {i : ℤ} {s : Time} {D D' : ℝ} (hD : D ≤ D') (p : Cell.Tag) :
    strip (closeSites i D) (X.physical (s - D.toNNReal : Time)) (X.physical s) p ⊆
      strip (closeSites i D') (X.physical (s - D'.toNNReal : Time)) (X.physical s) p := by
  rintro v ⟨h1,h2,h3⟩
  exact ⟨le_trans (show |(p.1:ℝ) - i| ≤ D from h1) hD,
    (phys_mono X (tsub_le_tsub_left (Real.toNNReal_le_toNNReal hD) s)).trans_lt h2,h3⟩

/-- **A mesh of tests.** For each j in a finite set there are tests at the radii 2^e D j. Each
fails with a chance that is exponentially small in the power 1-om of its radius. The mesh has at
most K h^n places. -/
theorem tests_of_mesh (hh : 1 ≤ h) (hρ : 0 < ρ) (hK : 0 ≤ K) (hc : 0 < c₀) (h0 : 0 < om)
    (h1 : om < 1) {ι : Type} (J : Finset ι) (x : ι → ℤ) (v : ι → Time) (D : ι → ℝ)
    (T : ℕ → ι → ℤ → Set ClockField) (card : (J.card : ℝ) ≤ K * h ^ n)
    (base : ∀ j ∈ J, 1 ≤ D j ∧ ρ * h ≤ D j ∧ v j ≤ r)
    (loc : ∀ e, ∀ j ∈ J, ∀ i, IsLocal (strip (closeSites i (2 ^ e * D j))
      (X.physical (r - v j - (2 ^ e * D j).toNNReal : Time)) (X.physical (r - v j : Time)))
      (T e j i))
    (chance : ∀ e, ∀ j ∈ J, ∀ i, X.law.real {ω | clocksOf X.N X.B ω ∈ T e j i} ≤
      K * Real.exp (-(c₀ * (2 ^ e * D j) ^ (1 - om))))
    (get : ∀ᵐ ω ∂X.law, ∀ k : ℤ, (∀ e, ∀ j ∈ J, clocksOf X.N X.B ω ∉ T e j (k + x j)) → Q k ω) :
    Tests X om h r ρ (K + K * ρ⁻¹ ^ n) (c₀ / 2) n Q := by
  classical
  have ex : ∀ j, ∃ L : ℕ, j ∈ J → D j ≤ 2 ^ L ∧ (2:ℝ) ^ L ≤ 2 * D j := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨L,hL⟩ := next_scale (base j hj).1
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose L₀ hL₀ using ex
  have hh0 : 0 < h := by linarith
  have two (L : ℕ) : (((2 ^ L : Time)) : ℝ) = 2 ^ L := by push_cast; rfl
  have two' (L : ℕ) : ((2:ℝ) ^ L).toNNReal = 2 ^ L := by
    rw [← two, Real.toNNReal_coe]
  have fit {L : ℕ} {j : ι} (hj : j ∈ J) (hL : L₀ j ≤ L) :
      2 ^ (L - L₀ j) * D j ≤ 2 ^ L ∧ (2:ℝ) ^ L ≤ 2 * (2 ^ (L - L₀ j) * D j) := by
    have e : (2:ℝ) ^ L = 2 ^ (L - L₀ j) * 2 ^ L₀ j := by rw [← pow_add]; congr 1; omega
    obtain ⟨a,b⟩ := hL₀ j hj
    have p : (0:ℝ) < 2 ^ (L - L₀ j) := by positivity
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left a p.le,by nlinarith⟩
  refine ⟨ι,fun L => {j ∈ J | L₀ j ≤ L},x,v,
    fun L j i => if j ∈ J ∧ L₀ j ≤ L then T (L - L₀ j) j i else ∅,?_,fun L => ?_,?_,?_,?_⟩
  · intro L j hj
    obtain ⟨hj,hL⟩ := Finset.mem_filter.1 hj
    obtain ⟨b1,b2,b3⟩ := base j hj
    refine ⟨b2.trans (((hL₀ j hj).1).trans (pow_le_pow_right₀ one_le_two hL)),b3⟩
  · rcases Finset.eq_empty_or_nonempty {j ∈ J | L₀ j ≤ L} with he | ⟨j,hj⟩
    · beta_reduce
      rw [he]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨hj,hL⟩ := Finset.mem_filter.1 hj
      have g1 : h ≤ ρ⁻¹ * 2 ^ L := by
        rw [← div_eq_inv_mul, le_div_iff₀ hρ, mul_comm]
        exact (base j hj).2.1.trans ((hL₀ j hj).1.trans (pow_le_pow_right₀ one_le_two hL))
      calc (({j ∈ J | L₀ j ≤ L} : Finset ι).card : ℝ) ≤ J.card := by
            exact_mod_cast Finset.card_filter_le _ _
        _ ≤ K * h ^ n := card
        _ ≤ K * (ρ⁻¹ * 2 ^ L) ^ n := by gcongr
        _ = K * ρ⁻¹ ^ n * (2 ^ L) ^ n := by rw [mul_pow]; ring
        _ ≤ (K + K * ρ⁻¹ ^ n) * (2 ^ L) ^ n := by gcongr; linarith
  · intro L j i
    change IsLocal _ (if j ∈ J ∧ L₀ j ≤ L then T (L - L₀ j) j i else ∅)
    split_ifs with hj
    · have g := (loc (L - L₀ j) j hj.1 i).mono (slab_strip_box (X := X) (fit hj.1 hj.2).1)
      rwa [two', ← two] at g
    · exact isLocal_empty _
  · intro L j hj i
    obtain ⟨hj,hL⟩ := Finset.mem_filter.1 hj
    simp only [hj, hL, and_self, ite_true]
    obtain ⟨f1,f2⟩ := fit hj hL
    have p : 0 < 2 ^ (L - L₀ j) * D j := by
      have := (base j hj).1
      positivity
    have g : (2:ℝ) ^ ((L:ℝ) * (1 - om)) ≤ 2 * (2 ^ (L - L₀ j) * D j) ^ (1 - om) := by
      rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc ((2:ℝ) ^ L) ^ (1 - om) ≤ (2 * (2 ^ (L - L₀ j) * D j)) ^ (1 - om) :=
            Real.rpow_le_rpow (by positivity) f2 (by linarith)
        _ = 2 ^ (1 - om) * (2 ^ (L - L₀ j) * D j) ^ (1 - om) :=
            Real.mul_rpow zero_le_two p.le
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
              (Real.rpow_one 2)
    refine (chance (L - L₀ j) j hj i).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
    have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ c₀ / 2 by positivity)
    linarith
  · filter_upwards [get] with ω hω k hk
    refine hω k fun e j hj hT => hk (e + L₀ j) j (Finset.mem_filter.2 ⟨hj,by omega⟩) ?_
    simpa only [hj, true_and, le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
      using hT

/-- The same with one radius at each place of the mesh. -/
theorem tests_of_one (hh : 1 ≤ h) (hρ : 0 < ρ) (hK : 0 ≤ K) (hc : 0 < c₀) (h0 : 0 < om)
    (h1 : om < 1) {ι : Type} (J : Finset ι) (x : ι → ℤ) (v : ι → Time) (D : ι → ℝ)
    (T : ι → ℤ → Set ClockField) (card : (J.card : ℝ) ≤ K * h ^ n)
    (base : ∀ j ∈ J, 1 ≤ D j ∧ ρ * h ≤ D j ∧ v j ≤ r)
    (loc : ∀ j ∈ J, ∀ i, IsLocal (strip (closeSites i (D j))
      (X.physical (r - v j - (D j).toNNReal : Time)) (X.physical (r - v j : Time))) (T j i))
    (chance : ∀ j ∈ J, ∀ i, X.law.real {ω | clocksOf X.N X.B ω ∈ T j i} ≤
      K * Real.exp (-(c₀ * D j ^ (1 - om))))
    (get : ∀ᵐ ω ∂X.law, ∀ k : ℤ, (∀ j ∈ J, clocksOf X.N X.B ω ∉ T j (k + x j)) → Q k ω) :
    Tests X om h r ρ (K + K * ρ⁻¹ ^ n) (c₀ / 2) n Q := by
  refine tests_of_mesh hh hρ hK hc h0 h1 J x v D (fun e j i => if e = 0 then T j i else ∅)
    card base (fun e j hj i => ?_) (fun e j hj i => ?_) ?_
  · rcases e with _ | e
    · simpa only [ite_true, pow_zero, one_mul] using loc j hj i
    · simpa using isLocal_empty _
  · rcases e with _ | e
    · simpa only [ite_true, pow_zero, one_mul] using chance j hj i
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, mem_empty_iff_false]
      rw [show {ω : S | False} = ∅ from rfl, measureReal_empty]
      positivity
  · filter_upwards [get] with ω hω k hk
    exact hω k fun j hj => by simpa using hk 0 j hj

end TetrominoDeposition.Mix
