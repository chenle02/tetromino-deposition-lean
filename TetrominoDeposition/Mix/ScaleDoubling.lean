/-
Le Chen. The scale doubles when the age is multiplied by a number J that
is common to all fractions. Book, Chapter 19, proof of E:mix-14.
-/
module

public import TetrominoDeposition.Mix.ScaleClosure
public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Mix.SlabSearch
public import TetrominoDeposition.Mix.SlabPath
public import TetrominoDeposition.Mix.WideBound
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram

universe v

lemma exp_decay_small {b : ℝ} (hb : 0 < b) (C : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ u : ℝ, 0 < u ∧ C * Real.exp (-(b * u)) ≤ θ := by
  have t : Filter.Tendsto (fun u : ℝ => C * Real.exp (-(b * u))) Filter.atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hb)).const_mul C
  rw [mul_zero] at t
  obtain ⟨u, h, h0⟩ := ((t.eventually (ge_mem_nhds hθ)).and
    (Filter.eventually_gt_atTop 0)).exists
  exact ⟨u, h0, h⟩

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The two tests on one slab: the shortfall out to D A², and the bound for all outputs. -/
def slabTest (s A δ η D M' ε : ℝ) (x y : ℤ) (q : ℝ) : Prop :=
  (|(y:ℝ)| ≤ D * A ^ 2 → q - s * X.speed 0 + η * |(x:ℝ) - y| / A ≤ -(δ * A)) ∧
    wideTest X s A M' ε x y q

lemma slabTest_prob {s A δ η D M' ε p : ℝ} (hs : 0 ≤ s)
    (h₁ : p ≤ X.law.real (shortfallOn X 0 s A δ η D 0))
    (h₂ : X.law.real (tested X 0 s (wideTest X s A M' ε))ᶜ ≤ 1 / 2) :
    p * (1 / 2) ≤ X.law.real (tested X 0 s (slabTest X s A δ η D M' ε)) := by
  rw [probReal_compl_eq_one_sub₀ (tested_law X le_rfl hs _).1] at h₂
  have e : shortfallOn X 0 s A δ η D 0 = tested X 0 s fun x y q =>
      |(y:ℝ)| ≤ D * A ^ 2 → q - s * X.speed 0 + η * |(x:ℝ) - y| / A ≤ -(δ * A) := by
    ext ω
    simp only [shortfallOn, tested, mem_ofPred_eq, Int.cast_zero, sub_zero]
    exact ⟨fun h x y q a b => h x y q b a, fun h x y q a b => h x y q b a⟩
  rw [e] at h₁
  refine (mul_le_mul h₁ (by linarith) (by norm_num) measureReal_nonneg).trans
    (tested_both X le_rfl hs ?_ ?_)
  · intro x y q q' h a b
    linarith [a b]
  · intro x y q q' h a
    unfold wideTest at a ⊢
    linarith

lemma slabs_future {t e s : ℝ} (h0 : 0 ≤ t) (ht : t ≤ e) (hs : 0 ≤ s) (T : ℤ → ℤ → ℝ → Prop)
    (k : ℕ) : X.Reads (X.future t) {ω | ∀ j < k, ω ∈ tested X (e + (j:ℕ) * s) s T} := by
  have := reads_none X (G := fun j => (tested X (e + (j:ℕ) * s) s T)ᶜ) k fun j _ =>
    (tested_future X h0 (ht.trans (le_add_of_nonneg_right (by positivity))) hs T).compl
  simpa only [mem_compl_iff, not_not] using this

/-- **Doubling, one diagram.** All constants are given numbers here. -/
theorem doubling_one {s T A B b U u δ η D M' ε p γ : ℝ} {k m : ℕ} (hs : 1 ≤ s) (hsT : s ≤ T)
    (hA : IsScale X s A) (hB : IsScale X T B) (hb : 0 < b) (hU : 0 < U) (hu : 0 < u)
    (hu₁ : U * Real.exp (-(b * u)) ≤ 1 / 10)
    (hu₂ : 2 * U / (1 - Real.exp (-(b * ε / 2))) * Real.exp (-(b * u)) ≤ 1 / 10)
    (hM : 0 < M') (hk : 0 < k)
    (hu₃ : 2 * U / (1 - Real.exp (-(b * (ε / k) / 2))) * Real.exp (-(b * M')) ≤ 1 / 2)
    (ε0 : 0 < ε) (hε : ε ≤ η) (hε' : ε ≤ 1 / 16) (hkδ : 3 * (2 * u) < k * δ)
    (hD : k * M' + 3 * (2 * u) < D / 8) (hp : 0 ≤ p) (hγ : γ = (p * (1 / 2)) ^ k) (hγ1 : γ ≤ 1)
    (hm : (1 - γ) ^ m ≤ 1 / 10) (hT : m * (k * s) ≤ T)
    (hdA : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ U * Real.exp (-(b * z)))
    (hdB : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * B ^ 2 →
      X.law.real (X.excess 0 T (1 / B) B 0 T z i j) ≤ U * Real.exp (-(b * z)))
    (hflat : X.law.real {ω | u * B < |X.score 0 T 0 0 ω - T * X.speed 0|} ≤
      U * Real.exp (-(b * u)))
    (hsh : p ≤ X.law.real (shortfallOn X 0 s A δ η D 0)) : 2 * A < B := by
  by_contra! hBA
  have s0 : 0 ≤ s := zero_le_one.trans hs
  have T0 : 0 ≤ T := s0.trans hsT
  have A0 := hA.scale_pos
  have B0 := hB.scale_pos
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have ks : 0 ≤ (k:ℝ) * s := by positivity
  have hAB : A ≤ B := IsScale.age_mono (by linarith) hsT hA hB
  let W := slabTest X s A δ η D M' (ε / k)
  have hW : p * (1 / 2) ≤ X.law.real (tested X 0 s W) := slabTest_prob X s0 hsh
    ((wide_bound X hA.1 hb hU hM (by positivity) hdA le_rfl s0 le_rfl).trans hu₃)
  let r := fun n : ℕ => T - n * (k * s)
  let G := fun n : ℕ => {ω | ∀ j < k, ω ∈ tested X (r (n + 1) + (j:ℕ) * s) s W}
  let P := fun (t : ℝ) (_ y : ℤ) (q : ℝ) =>
    q - t * X.speed 0 ≤ 2 * u * A + ε * |(y:ℝ)| / A
  let Q := fun n : ℕ => tested X 0 (r (n + 1)) (P (r (n + 1)))
  have r_succ (n : ℕ) : r (n + 1) + k * s = r n := by
    simp only [r]
    push_cast
    ring
  have r0 (n : ℕ) (hn : n < m) : 0 ≤ r (n + 1) := by
    have h : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right h ks
    simp only [r]
    linarith
  have r_anti {i j : ℕ} (h : i ≤ j) : r j ≤ r i := by
    have h : (i : ℝ) ≤ j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h ks
    simp only [r]
    linarith
  have hsearch : X.law.real {ω | ∀ n < m, ω ∈ G n → ω ∉ Q n} ≤ (1 - γ) ^ m + 1 / 10 := by
    refine search X hγ1 (by norm_num) m ?_ ?_ ?_ ?_ ?_ ?_ (r := r)
    · intro n hn
      have := (slabs_prob X s0 (r0 n hn) (by positivity) W hW k).1
      rwa [r_succ] at this
    · intro n hn i hi
      exact slabs_future X ((r0 n hn).trans (r_anti (Nat.le_succ n))) (r_anti hi) s0 W k
    · intro n hn i hi
      exact slabs_future X (r0 n hn) (r_anti (Nat.succ_le_succ hi)) s0 W k
    · intro n hn
      exact tested_past X le_rfl (r0 n hn) (by rw [zero_add]) _
    · intro n hn
      rw [hγ]
      exact (slabs_prob X s0 (r0 n hn) (by positivity) W hW k).2
    · intro n hn
      refine (measureReal_mono (compl_subset_compl.2 ?_)).trans
        ((wide_bound X hB.1 hb hU hu ε0 hdB le_rfl (r0 n hn)
          ((r_anti (Nat.zero_le _)).trans (by simp [r]))).trans hu₂)
      intro ω h x y q hq
      have h := h x y q hq
      unfold wideTest at h
      have a₁ : 0 ≤ |(x:ℝ) - y| / (2 * B) := by positivity
      have a₂ : ε * |(y:ℝ)| / B ≤ ε * |(y:ℝ)| / A :=
        div_le_div_of_nonneg_left (by positivity) A0 hAB
      have a₃ := mul_le_mul_of_nonneg_left hBA hu.le
      change q - r (n + 1) * X.speed 0 ≤ _
      linarith
  have hsuf := (hdB u hu 0 0 le_rfl (by simp; positivity)).trans hu₁
  have hfl := hflat.trans hu₁
  set F := {ω | ∀ n < m, ω ∈ G n → ω ∉ Q n}
  set E := X.excess 0 T (1 / B) B 0 T u 0 0
  set H := {ω | u * B < |X.score 0 T 0 0 ω - T * X.speed 0|}
  have hall : X.law.real univ ≤ X.law.real (F ∪ (E ∪ H)) := by
    refine real_event_le ?_
    filter_upwards [(kernel (X := X)).1] with ω hg _
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨hF, hE, hH⟩ := h
    simp only [F, mem_ofPred_eq, not_forall, not_not] at hF
    obtain ⟨n, hn, hG, hQ⟩ := hF
    have hw : 0 ≤ (n:ℝ) * (k * s) := by positivity
    have eT : r (n + 1) + (k * s + n * (k * s)) = T := by
      rw [← add_assoc, r_succ]
      simp only [r]
      ring
    obtain ⟨x, hx⟩ := score_winner hg.1 hg.2 0 T 0 0
    have hMA : u * B ≤ 2 * u * A := by
      have := mul_le_mul_of_nonneg_left hBA hu.le
      linarith
    refine slabs_false (g := X.speed 0) (w := n * (k * s)) hg.1 s0 (r0 n hn) hw A0 hk ε0.le hε hε'
      hkδ hD hQ (fun j hj x y q hq => hG j hj x y q hq) ?_ (by rw [eT]; exact hx) ?_
    · intro x q hq
      by_contra! hc
      refine hE ⟨n * (k * s), ⟨hw, by linarith [r0 n hn]⟩, 0, ⟨le_rfl, le_rfl⟩, x, q, ?_, ?_⟩
      · rwa [show T - n * (k * s) = r (n + 1) + k * s by rw [r_succ]]
      · rw [zero_mul, sub_zero, Int.cast_zero, sub_zero]
        have : |(x:ℝ)| / (4 * A) ≤ 1 / B / 2 * |(x:ℝ)| := by
          rw [show 1 / B / 2 * |(x:ℝ)| = |(x:ℝ)| / (2 * B) by
            rw [div_div, one_div_mul_eq_div, mul_comm B]]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        linarith
    · rw [eT]
      have h1 : |X.score 0 T 0 0 ω - T * X.speed 0| ≤ u * B := not_lt.1 hH
      have := (abs_le.1 h1).1
      linarith
  rw [probReal_univ] at hall
  have b₁ := measureReal_union_le (μ := X.law) F (E ∪ H)
  have b₂ := measureReal_union_le (μ := X.law) E H
  linarith

end OneDiagram

/-- **Doubling.** The factor J and the first age are common to all fractions. -/
theorem scale_doubling (hd : UniformDisplacement.{v}) (hsh : UniformShortfall.{v}) :
    ∃ (J : ℕ) (s₀ : ℝ), 2 ≤ J ∧ 1 ≤ s₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s T A B : ℝ), s₀ ≤ s → J * s ≤ T →
        IsScale X s A → IsScale X T B → 2 * A < B := by
  obtain ⟨D₁, b, U, -, hb, hU, hd⟩ := hd
  obtain ⟨δ, η, s₁, δ0, η0, h₁, hsh⟩ := hsh
  let ε := min η (1 / 16)
  have ε0 : 0 < ε := lt_min η0 (by norm_num)
  obtain ⟨u, u0, hu⟩ := exp_decay_small hb (max U (2 * U / (1 - Real.exp (-(b * ε / 2)))))
    (show (0:ℝ) < 1 / 10 by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (2 * u) / δ)
  have k0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hkδ : 3 * (2 * u) < k * δ := (div_lt_iff₀ δ0).1 hk
  obtain ⟨M', M0, hM⟩ := exp_decay_small hb (2 * U / (1 - Real.exp (-(b * (ε / k) / 2))))
    (show (0:ℝ) < 1 / 2 by norm_num)
  let D := 8 * (k * M' + 3 * (2 * u)) + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  obtain ⟨p, p0, hsh⟩ := hsh D hD
  let p' := min p 1
  have p0' : 0 < p' := lt_min p0 one_pos
  let γ := (p' * (1 / 2)) ^ k
  have γ0 : 0 < γ := by positivity
  have γ1 : γ ≤ 1 := pow_le_one₀ (by positivity) (by linarith [min_le_right p 1])
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 10 by norm_num)
    (show 1 - γ < 1 by linarith)
  refine ⟨m * k + 2, s₁, by omega, h₁, fun S _ X s T A B hs hT hA hB => ?_⟩
  have s1 : 1 ≤ s := h₁.trans hs
  push_cast at hT
  have mk : 0 ≤ (m:ℝ) * k * s := by positivity
  have hsT : s ≤ T := by linarith
  have e0 := (Real.exp_pos (-(b * u))).le
  exact doubling_one X s1 hsT hA hB hb hU u0
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) e0).trans hu)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) e0).trans hu) M0 (by exact_mod_cast k0) hM ε0
    (min_le_left _ _) (min_le_right _ _) hkδ (by simp only [D]; linarith) p0'.le rfl γ1 hm.le
    (by linarith) (hd S X s A s1 hA).1 (hd S X T B (s1.trans hsT) hB).1
    (((hd S X T B (s1.trans hsT) hB).2 T (by linarith) le_rfl).1 u u0).1
    ((min_le_left _ _).trans (hsh S X s A hs hA 0 0 le_rfl).2)

end TetrominoDeposition.Mix
