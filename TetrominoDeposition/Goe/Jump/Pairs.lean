/-
Le Chen. The probability that both tests nearly reach their extreme values in one cell is at
most the product of the two probabilities, and the first factor is summable over the cells.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Total
public import TetrominoDeposition.Goe.Jump.Barrier
public import TetrominoDeposition.Goe.Jump.Sweep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- A bound at the rational sites of an interval holds on the interval. -/
lemma rat_extend {c d : ℝ} (h : c < d) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (le : ∀ q ∈ rats (Icc c d), f q ≤ g q) : ∀ r ∈ Icc c d, f r ≤ g r := by
  intro r hr
  refine closure_minimal (s := {x | x ∈ Icc c d ∧ ∃ q : ℚ, (q : ℝ) = x}) (t := {x | f x ≤ g x})
    ?_ (isClosed_le hf hg) (fine_Icc h hr)
  rintro _ ⟨hx, q, rfl⟩
  exact le q hx

/-- A site where a bounded profile is within Δ of its supremum. -/
lemma near_site {F : Set ℚ} (ne : F.Nonempty) {U : Path} (bd : BddAbove (U '' F)) {Δ : ℝ}
    (hΔ : 0 < Δ) : ∃ x ∈ F, ∀ q ∈ F, U q ≤ U x + Δ := by
  obtain ⟨_, ⟨x, hx, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (ne.image U)
    (show sSup (U '' F) - Δ < sSup (U '' F) by linarith)
  exact ⟨x, hx, fun q hq => by linarith [le_csSup bd (mem_image_of_mem U hq)]⟩

lemma cont_bdd {f : ℝ → ℝ} (hf : Continuous f) (c d : ℝ) :
    BddAbove (pathQ f '' rats (Icc c d)) := by
  refine ((isCompact_Icc (a := c) (b := d)).image hf).bddAbove.mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl⟩

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ} [IsProbabilityMeasure Q]
  {w : ℚ} {M Δ η : ℝ}

/-- **Both tests in one cell.** -/
theorem both_bound (hB : TwoSidedMotion Q B) (w0 : 0 < w) (M0 : 0 < M) (hΔ : 0 < Δ) (hη : 0 ≤ η)
    (st : pathLaw Q B {G | ¬ Steady w M Δ G} ≤ ENNReal.ofReal η) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {x y : ℚ} (hx : x ∈ inner M) (hy : y ∈ outer M)
    (hxy : |(x : ℝ) - y| ≤ 10 * w) :
    (pathLaw Q B).real (both (inner M) (outer M) (pathQ u) (pathQ v) Δ x y) ≤
      (Q.real {σ | B σ ∈ near (Icc (-M) M) u (2 * Δ) x} + η) *
        (Q.real {σ | (fun r => -B σ r) ∈ near (Icc (-(2 * M)) (2 * M)) v (2 * Δ) y} + η) + η := by
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  let N : Set S := {σ | ¬ Steady w M Δ (pathQ (B σ))}
  have hN : Q.real N ≤ η := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hη (le_trans ?_ st)
    rw [pathLaw]
    exact Measure.le_map_apply mB.aemeasurable {G | ¬ Steady w M Δ G}
  let f : ℝ → ℝ := fun r => u x - u r + 5 * Δ
  let g : ℝ → ℝ := fun r => v r - v y - 4 * Δ
  let A : Set S := {σ | ∀ r ∈ Icc (-M) M, B σ r - B σ y ≤ f r}
  let A' : Set S := {σ | ∀ r ∈ Icc (-(2 * M)) (2 * M), g r ≤ B σ r - B σ y}
  have close {σ : S} (h : σ ∉ N) : |B σ x - B σ y| ≤ Δ / 2 := by
    simp only [N, mem_ofPred_eq, not_not] at h
    exact h x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
  have s1 : (fun σ => pathQ (B σ)) ⁻¹' both (inner M) (outer M) (pathQ u) (pathQ v) Δ x y ⊆
      (A ∩ A') ∪ N := by
    intro σ hσ
    by_cases hn : σ ∈ N
    · exact Or.inr hn
    have cl := abs_le.1 (close hn)
    have cB := hB.continuous σ
    refine Or.inl ⟨rat_extend (by linarith) (by fun_prop) (by fun_prop) fun q hq => ?_,
      rat_extend (by linarith) (by fun_prop) (by fun_prop) fun q hq => ?_⟩
    · have h : B σ q + u q ≤ B σ x + u x + 4 * Δ := hσ.1 q hq
      simp only [f]
      linarith [cl.2]
    · have h : -B σ q + v q ≤ -B σ y + v y + 4 * Δ := hσ.2 q hq
      simp only [g]
      linarith
  have s2 : A ⊆ {σ | B σ ∈ near (Icc (-M) M) u (2 * Δ) x} ∪ N := by
    intro σ hσ
    by_cases hn : σ ∈ N
    · exact Or.inr hn
    have cl := abs_le.1 (close hn)
    refine Or.inl fun r hr => ?_
    have h := hσ r hr
    simp only [f] at h
    linarith [cl.1]
  have s3 : A' ⊆ {σ | (fun r => -B σ r) ∈ near (Icc (-(2 * M)) (2 * M)) v (2 * Δ) y} := by
    intro σ hσ r hr
    have h := hσ r hr
    simp only [g] at h
    dsimp only
    linarith
  have h1 : Q.real A ≤ Q.real {σ | B σ ∈ near (Icc (-M) M) u (2 * Δ) x} + η :=
    (measureReal_mono s2).trans ((measureReal_union_le _ _).trans (by linarith))
  have h2 : Q.real A' ≤
      Q.real {σ | (fun r => -B σ r) ∈ near (Icc (-(2 * M)) (2 * M)) v (2 * Δ) y} + η :=
    (measureReal_mono s3).trans (by linarith)
  have h3 : Q.real (A ∩ A') ≤ Q.real A * Q.real A' :=
    barriers hB (b := y) (by linarith) (by linarith) (by fun_prop) (by fun_prop)
  rw [pathLaw, map_measureReal_apply mB (both_meas _ _ _ _ _ _ _)]
  calc _ ≤ Q.real (A ∩ A') + Q.real N := (measureReal_mono s1).trans (measureReal_union_le _ _)
    _ ≤ Q.real A * Q.real A' + η := add_le_add h3 hN
    _ ≤ _ := by gcongr

variable {κ₁ κ₂ κ' : Measure Ker} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  [IsProbabilityMeasure κ'] {z₀ : ℚ} {ρ l m₀ ε : ℝ} {n : ℕ} {ψ : ℝ → ℝ} {m : ℕ}
  {φ : (Fin m → ℝ) → ℝ} {C : ℝ}

instance : IsProbabilityMeasure (pathLaw Q B) := by unfold pathLaw; infer_instance

/-- **The comparison for a fixed forward profile u and all reverse profiles v.** -/
theorem compare_all (hB : TwoSidedMotion Q B) (T : Tests ψ φ C) (fr : Frame w z₀ M ρ l m₀ n)
    (kit : Kit κ₁ κ₂ κ' (pathLaw Q B) w ρ l m₀ ε) (cm : Calm κ₁ κ' (pathLaw Q B) w M Δ η)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hΔ : 0 < Δ) {L : ℝ} (hL : 0 < L) (N : ℕ) {u : ℝ → ℝ}
    (hu : Continuous u) :
    ∃ (I : Finset (Fin n)) (α : Fin n → ℝ), (∀ k, 0 ≤ α k) ∧
      ∑ k ∈ I, α k ≤ L * (11 + (2 * Δ) ^ 2 / w) +
        n * (Real.exp (N * (N + 1) / 2 * 128) / L ^ N) ∧
      (∀ k ∈ I, |(z₀ : ℝ) + (k : ℕ) * w| ≤ M + 6 * w) ∧
      ∀ (v : Fin m → ℝ → ℝ) (b : Fin n → Fin m → ℝ), (∀ i, Continuous (v i)) →
        (∀ k ∈ I, ∀ i, ∀ y ∈ Icc ((z₀ : ℝ) + (k : ℕ) * w - 4 * w) (z₀ + (k : ℕ) * w + 6 * w),
          Q.real {σ | (fun r => -B σ r) ∈ near (Icc (-(2 * M)) (2 * M)) (v i) (2 * Δ) y} ≤
            b k i) →
        |pairMean ψ φ κ₁ (pathLaw Q B) M (pathQ u) (fun i => pathQ (v i)) -
          pairMean ψ φ κ₂ (pathLaw Q B) M (pathQ u) (fun i => pathQ (v i))| ≤
          8 * C * Δ ^ 2 * ∑ k ∈ I, ∑ i, ((α k + η) * (b k i + η) + η) +
            n * (24 * C * η + 36 * C * ε) := by
  classical
  have C0 := T.pos
  have w0 := fr.w0
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have M0 : 0 < M := by linarith [fr.wM]
  let cell (k : Fin n) : Set ℚ := Icc (z₀ + (k : ℕ) * w - 4 * w) (z₀ + (k : ℕ) * w + 6 * w)
  have cast {k : Fin n} {q : ℚ} (h : q ∈ cell k) :
      (q : ℝ) ∈ Icc ((z₀ : ℝ) + (k : ℕ) * w - 4 * w) (z₀ + (k : ℕ) * w + 6 * w) := by
    have h1 : ((z₀ + (k : ℕ) * w - 4 * w : ℚ) : ℝ) ≤ q := by exact_mod_cast h.1
    have h2 : (q : ℝ) ≤ ((z₀ + (k : ℕ) * w + 6 * w : ℚ) : ℝ) := by exact_mod_cast h.2
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  have sub : inner M ⊆ outer M := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  let I : Finset (Fin n) := Finset.univ.filter fun k => (inner M ∩ cell k).Nonempty
  have hI {k : Fin n} : k ∈ I ↔ (inner M ∩ cell k).Nonempty := by simp [I]
  have bu := cont_bdd hu (-M) M
  have ex (k : Fin n) : ∃ x : ℚ, k ∈ I → x ∈ inner M ∩ cell k ∧
      ∀ q ∈ inner M ∩ cell k, pathQ u q ≤ pathQ u x + Δ := by
    by_cases hk : k ∈ I
    · obtain ⟨x, h1, h2⟩ := near_site (hI.1 hk) (bu.mono (image_mono inter_subset_left)) hΔ
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose x hx using ex
  let α : Fin n → ℝ := fun k => Q.real {σ | B σ ∈ near (Icc (-M) M) u (2 * Δ) (x k)}
  refine ⟨I, α, fun k => measureReal_nonneg, ?_, fun k hk => ?_, fun v b hv hb => ?_⟩
  · exact sweep hB (by linarith) w0' hL N n I (fun k => (x k : ℝ)) fun k hk =>
      ⟨(hx k hk).1.1, cast (hx k hk).1.2⟩
  · have h1 := (hx k hk).1.1
    have h2 := cast (hx k hk).1.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have bv (i : Fin m) := cont_bdd (hv i) (-(2 * M)) (2 * M)
  have ey (k : Fin n) (i : Fin m) : ∃ y : ℚ, k ∈ I → y ∈ outer M ∩ cell k ∧
      ∀ q ∈ outer M ∩ cell k, pathQ (v i) q ≤ pathQ (v i) y + Δ := by
    by_cases hk : k ∈ I
    · obtain ⟨y, h1, h2⟩ := near_site ((hI.1 hk).mono (inter_subset_inter_left _ sub))
        ((bv i).mono (image_mono inter_subset_left)) hΔ
      exact ⟨y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose y hy using ey
  refine (compare T fr kit cm hε hη hΔ.le bu bv I x y (fun k hk => ⟨hx k hk, fun i => hy k i hk⟩)
    fun k hk q hq hc => hk (hI.2 ⟨q, hq, hc⟩)).trans ?_
  gcongr with k hk i
  refine (both_bound hB w0 M0 hΔ hη cm.osc hu (hv i) (hx k hk).1.1 (hy k i hk).1.1 ?_).trans ?_
  · have h1 := cast (hx k hk).1.2
    have h2 := cast (hy k i hk).1.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h := hb k hk i (y k i) (cast (hy k i hk).1.2)
    have a0 : 0 ≤ α k := measureReal_nonneg
    gcongr

end TetrominoDeposition.Goe.Jump
