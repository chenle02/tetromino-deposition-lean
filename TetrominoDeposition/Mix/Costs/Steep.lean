/-
Le Chen. Proof of L:mix-cost: the lower bound for paths that are steeper
than the speed of the age rs. E:mix-51 is used at the two slopes ± lam on a grid of ages.
Joins at one site prolong a path to the grid. The far end of a path is found by the bound for
short paths. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Parts
public import TetrominoDeposition.Mix.Costs.BandProb
public import TetrominoDeposition.Mix.Costs.Near
import TetrominoDeposition.Mix.PathCost.Dual
import TetrominoDeposition.Mix.Bins.Windows
import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Cell.QuietCut
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)
open Shells.Variables (kappa)

universe v

/-- The lower bound with the slopes ± lam for one interval of ages and all outputs near z. -/
theorem tilted_floor (HB : UniformTiltedBound.{v}) {P ξ : ℝ} (hP : 0 < P) (hξ : 0 < ξ) :
    ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A M e z lam : ℝ), r₀ ≤ r → M₀ ≤ M →
        IsScale X r A → 0 ≤ e → |lam * A| ≤ P →
          X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z| ≤ M * A ^ 2 →
            CostsAtLeast X e (e + M * r) x y
              (lam * |(x:ℝ) - y| - M * r * kappa X.speed lam - ξ * M * A) ω} ≤
            C * Real.exp (-(c * M)) := by
  obtain ⟨c, C, M₀, r₀, hc, hC, hM₀, hr₀, hb⟩ := HB 2 P ξ two_pos hP hξ
  refine ⟨2 * C, c, M₀, r₀, by positivity, hc, hM₀, hr₀, ?_⟩
  intro S _ X r A M e z lam hr hM hA he hlam
  have := X.prob
  have A0 : 0 < A := by linarith [hA.1]
  have hMr : 0 ≤ M * r := mul_nonneg (by linarith) (by linarith)
  let E : ℝ → Set S := fun u => {ω | ∃ y : ℤ, |(y:ℝ) - z| ≤ 2 * M * A ^ 2 / 2 ∧
    M * r * X.speed (u / A) + ξ * M * A < X.score e (M * r) (u / A) y ω}
  have h₁ : X.law.real (E (lam * A)) ≤ C * Real.exp (-(c * M)) :=
    hb S X M r A _ e z hM hr hA hlam he
  have h₂ : X.law.real (E (-(lam * A))) ≤ C * Real.exp (-(c * M)) :=
    hb S X M r A _ e z hM hr hA (by rwa [abs_neg]) he
  have incl : X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z| ≤ M * A ^ 2 →
      CostsAtLeast X e (e + M * r) x y
        (lam * |(x:ℝ) - y| - M * r * kappa X.speed lam - ξ * M * A) ω} ≤
      X.law.real (E (lam * A) ∪ E (-(lam * A))) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [Cell.search_event X.clocks.1,
      ae_all_iff.2 fun a => Cell.quiet_at X.clocks.1 a (X.physical e),
      ae_all_iff.2 fun a => Cell.quiet_at X.clocks.1 a (X.physical (e + M * r))]
      with ω hω q₁ q₂ hbad
    by_contra hgood
    refine hbad fun x y hx w hw q V hp => ?_
    obtain ⟨cs, hrun⟩ := (Bins.piece_iff_runs hw q₁ q₂).1 ⟨V, hp⟩
    rw [add_sub_cancel_left]
    have key (u : ℝ) (hu : ω ∉ E u) : u / A * ((y:ℝ) - x) - pathCost X (M * r) q ≤
        M * r * X.speed (u / A) + ξ * M * A - M * r * X.speed 0 := by
      have h2 := Bins.path_pays hω.1 hω.2 he hMr (u / A) hrun
      have h3 : X.score e (M * r) (u / A) x ω ≤ M * r * X.speed (u / A) + ξ * M * A := by
        by_contra h4
        exact hu ⟨x, by linarith, not_le.1 h4⟩
      linarith
    have k₁ := key _ fun h => hgood (.inl h)
    have k₂ := key _ fun h => hgood (.inr h)
    rw [neg_div, Speed.speed_even] at k₂
    rw [mul_div_cancel_right₀ _ A0.ne'] at k₁ k₂
    unfold kappa
    rcases abs_cases ((x:ℝ) - y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  calc _ ≤ _ := incl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

/-- The bounds on the grid, joins at one site and the bound for short paths give the lower bound for
all ages of the window. -/
theorem steep_of {s H z W R G m K lam κ ξ : ℝ} {n : ℕ} (hm : 0 < m) (hn : H = n * m)
    (hn6 : 6 ≤ n) (hs : 2 * m ≤ s) (hκ : 0 ≤ κ) (hN : Near X s (4 * H) z W R ω)
    (hW : 0 ≤ R) (hG : W + 30 * R ≤ G)
    (hJ : ∀ p : ℤ, |(p:ℝ) - z| ≤ G → ∀ a b : ℝ, s - 2 * m ≤ a → b ≤ s + 4 * H + 3 / 2 * m →
      m / 2 ≤ b - a → b - a ≤ 2 * m → Connects X a b p p K ω)
    (hT : ∀ i ∈ Finset.range (4 * n + 4), ∀ j ∈ Finset.range (4 * n + 4),
      H ≤ ((j:ℝ) - i) * m → ∀ x y : ℤ, |(x:ℝ) - z| ≤ G →
        CostsAtLeast X (s - 2 * m + i * m) (s - 2 * m + i * m + ((j:ℝ) - i) * m) x y
          (lam * |(x:ℝ) - y| - ((j:ℝ) - i) * m * κ - ξ) ω)
    {r f : ℝ} {x y : ℤ} (hw : InWindow s H W z r f x y) :
    CostsAtLeast X r f x y (lam * |(x:ℝ) - y| - (f - r) * κ - (3 * m * κ + ξ + 2 * K)) ω := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  have hn6' : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have hH : 0 < H := by rw [hn]; positivity
  have hn1 : H * 1 = n * m := by rw [mul_one, hn]
  intro w hbw q V hp
  have hd := (hN r f w x y q V h1 (by linarith) h2 hbw hp h5).1
  have hx : |(x:ℝ) - z| ≤ G := by
    rcases h5 with h | h
    · linarith
    · have := abs_sub_le (x:ℝ) y z
      linarith
  have hy : |(y:ℝ) - z| ≤ G := by
    rcases h5 with h | h
    · have := abs_sub_le (y:ℝ) x z
      rw [abs_sub_comm (y:ℝ) x] at this
      linarith
    · linarith
  obtain ⟨⟨j, hj, j1, j2⟩, -⟩ := grid_age (s := s) hm hn1 (t := f) (by linarith) (by linarith)
  obtain ⟨-, i, hi, i1, i2⟩ := grid_age (s := s) hm hn1 (t := r) h1 (by linarith)
  have i0 : 0 ≤ (i:ℝ) * m := by positivity
  have e : s - 2 * m + i * m + ((j:ℝ) - i) * m = s - 2 * m + j * m := by ring
  have hl : H ≤ ((j:ℝ) - i) * m := by linarith
  have hu : ((j:ℝ) - i) * m ≤ (f - r) + 3 * m := by linarith
  have h6 := hT i hi j hj hl x y hx
  rw [e] at h6
  have h7 := costs_inside (by linarith) (by linarith : s - 2 * m + i * m ≤ r)
    (by linarith : r < f) (by linarith : f ≤ s - 2 * m + j * m)
    (hJ x hx _ _ (by linarith) (by linarith) (by linarith) (by linarith)) h6
    (hJ y hy _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  refine le_trans ?_ (h7 w hbw q V hp)
  have := mul_le_mul_of_nonneg_right hu hκ
  linarith

/-- The union over the joins and the grid, for one window. -/
theorem steep_union {s H z W R G m B A K lam κ ξ N N₂ α β γ : ℝ} {n : ℕ} (hm : 0 < m)
    (hn : H = n * m) (hn6 : 6 ≤ n) (hs : 2 * m ≤ s) (hκ : 0 ≤ κ) (hW : 0 < W) (hR : 0 ≤ R)
    (hG : W + 30 * R ≤ G) (hA : 0 < A) (hAB : A ≤ B) (g₁ : G = N * W) (g₂ : G = N₂ * A ^ 2)
    (hγ : 0 ≤ γ) (p₁ : X.law.real {ω | ¬ Near X s (4 * H) z W R ω} ≤ α)
    (p₂ : ∀ a : ℤ, X.law.real (joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + a * A ^ 2))ᶜ ≤ β)
    (p₃ : ∀ (i j : ℕ) (a : ℤ), H ≤ ((j:ℝ) - i) * m → j < 4 * n + 4 →
      X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - (z + a * W)| ≤ W →
        CostsAtLeast X (s - 2 * m + i * m) (s - 2 * m + i * m + ((j:ℝ) - i) * m) x y
          (lam * |(x:ℝ) - y| - ((j:ℝ) - i) * m * κ - ξ) ω} ≤ γ) :
    X.law.real {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H W z r f x y → CostsAtLeast X r f x y
      (lam * |(x:ℝ) - y| - (f - r) * κ - (3 * m * κ + ξ + 2 * K)) ω} ≤
        α + (cells N₂).card * β + (4 * n + 4) ^ 2 * (cells N).card * γ := by
  have := X.prob
  let E₁ : Set S := {ω | ¬ Near X s (4 * H) z W R ω}
  let E₂ : ℤ → Set S := fun a => (joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + a * A ^ 2))ᶜ
  let E₃ : (ℕ × ℕ) × ℤ → Set S := fun a => {ω | H ≤ ((a.1.2:ℝ) - a.1.1) * m ∧
    ¬ ∀ x y : ℤ, |(x:ℝ) - (z + a.2 * W)| ≤ W →
      CostsAtLeast X (s - 2 * m + a.1.1 * m) (s - 2 * m + a.1.1 * m + ((a.1.2:ℝ) - a.1.1) * m) x y
        (lam * |(x:ℝ) - y| - ((a.1.2:ℝ) - a.1.1) * m * κ - ξ) ω}
  let I₃ := (Finset.range (4 * n + 4) ×ˢ Finset.range (4 * n + 4)) ×ˢ cells N
  have hE₃ (a : (ℕ × ℕ) × ℤ) (ha : a ∈ I₃) : X.law.real (E₃ a) ≤ γ := by
    by_cases h : H ≤ ((a.1.2:ℝ) - a.1.1) * m
    · have h1 : a.1.2 < 4 * n + 4 :=
        Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_product.1 ha).1).2
      exact (measureReal_mono (fun ω (hω : ω ∈ E₃ a) => hω.2) (measure_ne_top _ _)).trans
        (p₃ a.1.1 a.1.2 a.2 h h1)
    · have : E₃ a = ∅ := by
        ext ω
        simp only [E₃, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun k => h k.1
      rwa [this, measureReal_empty]
  have hsub : {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H W z r f x y → CostsAtLeast X r f x y
      (lam * |(x:ℝ) - y| - (f - r) * κ - (3 * m * κ + ξ + 2 * K)) ω} ⊆
        E₁ ∪ (⋃ a ∈ cells N₂, E₂ a) ∪ ⋃ a ∈ I₃, E₃ a := by
    intro ω hω
    by_contra hbad
    simp only [mem_union, not_or] at hbad
    obtain ⟨⟨b₁, b₂⟩, b₃⟩ := hbad
    refine hω fun r f x y h1 => steep_of (G := G) hm hn hn6 hs hκ (not_not.1 b₁) hR hG ?_ ?_ h1
    · intro p hp a b ha hb h3 h4
      obtain ⟨l, hl, hl'⟩ := Shells.Costs.window_index (R := N₂) (by positivity : 0 < A ^ 2)
        (y := (p:ℝ) - z) (by rw [g₂] at hp; linarith [sq_nonneg A])
      have h5 : ω ∈ joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + l * A ^ 2) := by
        by_contra h6
        exact b₂ (mem_iUnion₂.2 ⟨l, hl, h6⟩)
      have h6 : |(p:ℝ) - (z + l * A ^ 2)| ≤ (4 * n + 8) * B ^ 2 := by
        have h7 : A ^ 2 ≤ B ^ 2 := by gcongr
        have h8 : (0:ℝ) ≤ n * B ^ 2 := by positivity
        rw [← sub_sub]
        nlinarith [sq_nonneg B]
      exact h5 a b p p ha (by rw [hn] at hb; linarith) h3 h4 h6 h6
    · intro i hi j hj h3 x y hx
      obtain ⟨l, hl, hl'⟩ := Shells.Costs.window_index (R := N) hW
        (y := (x:ℝ) - z) (by rw [g₁] at hx; linarith)
      by_contra h4
      refine b₃ (mem_iUnion₂.2 ⟨((i, j), l),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hl⟩, h3, fun h5 => h4 (h5 x y ?_)⟩)
      rwa [← sub_sub]
  have hc : (I₃.card : ℝ) = (4 * n + 4) ^ 2 * (cells N).card := by
    simp only [I₃]
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have q₂ : X.law.real (⋃ a ∈ cells N₂, E₂ a) ≤ (cells N₂).card * β := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => p₂ a).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have q₃ : X.law.real (⋃ a ∈ I₃, E₃ a) ≤ (4 * n + 4) ^ 2 * (cells N).card * γ := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE₃).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hc]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add p₁ q₂)) q₃)

end OneSample

/-- The errors are at most the part ε of the cost beyond the speed qs. -/
lemma steep_error {ε c₀ M A ρ H m κ lam qs I K d h : ℝ} {n : ℕ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hM : 0 < M) (hA : 0 < A) (hρ : 0 < ρ) (hn : 0 < (n:ℝ)) (hMρ : M * ρ = H) (hm : m = H / n)
    (hlam : 0 ≤ lam) (low : c₀ * (A / ρ) ≤ lam * qs - κ) (κI : ρ * κ ≤ I * A)
    (hnI : 18 * I ≤ ε * c₀ * n) (hK : 2 * K ≤ ε * c₀ / 3 * (M * A)) (hh : H ≤ h)
    (hd : qs * h ≤ d) :
    (1 - ε) * (lam * d - h * κ) ≤
      lam * d - h * κ - (3 * m * κ + ε * c₀ / 6 * (M * A) + 2 * K) := by
  have hH : 0 < H := by rw [← hMρ]; positivity
  have h3 : c₀ * (M * A) ≤ lam * d - h * κ := by
    calc c₀ * (M * A) = H * (c₀ * (A / ρ)) := by rw [← hMρ]; field_simp
      _ ≤ h * (c₀ * (A / ρ)) := by gcongr
      _ ≤ h * (lam * qs - κ) := mul_le_mul_of_nonneg_left low (hH.le.trans hh)
      _ = lam * (qs * h) - h * κ := by ring
      _ ≤ _ := by gcongr
  have h4 : 3 * m * κ ≤ ε * c₀ / 6 * (M * A) := by
    have h5 : 3 * m * κ = 3 * M * (ρ * κ) / n := by rw [hm, ← hMρ]; ring
    rw [h5, div_le_iff₀ hn]
    calc 3 * M * (ρ * κ) ≤ 3 * M * (I * A) := by gcongr
      _ = 18 * I * (M * A) / 6 := by ring
      _ ≤ ε * c₀ * n * (M * A) / 6 := by gcongr
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_left h3 hε.le
  have h6 : 0 < ε * c₀ * (M * A) := by positivity
  linarith

/-- **The lower bound beyond the speed of the age rs.** -/
theorem steepBound (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HJ : UniformJoins.{v})
    (HB : UniformTiltedBound.{v}) : SteepBound.{v} := by
  intro ε hε _
  obtain ⟨⟨c₀, P, _, _, t₁, hc₀, hP1, -, -, -, hφ⟩, hκ⟩ := PathCost.uniformDualCost HS HP
  obtain ⟨I, t₂, hI, -, hκ⟩ := hκ P (by linarith)
  obtain ⟨k, hk, hJk⟩ := HJ
  obtain ⟨_, _, s₀, -, -, hs₀, hS⟩ := HS
  obtain ⟨_, _, _, t₀, -, -, -, -, ht₀, hR⟩ := HP
  have hεc : 0 < ε * c₀ := by positivity
  let n : ℕ := ⌈18 * I / (ε * c₀)⌉₊ + 6
  have hn6 : 6 ≤ n := Nat.le_add_left _ _
  have hn6' : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have n0 : (0:ℝ) < n := by linarith
  have hnI : 18 * I ≤ ε * c₀ * n := by
    have h1 : 18 * I / (ε * c₀) ≤ n := (Nat.le_ceil _).trans (by simp [n])
    rw [div_le_iff₀ hεc] at h1
    linarith
  obtain ⟨J, hJ1, hJ⟩ := hJk (4 * n + 8) (by linarith)
  obtain ⟨F, c, M₀, r₂, hF, hc, hM₀, hr₂, hT⟩ :=
    tilted_floor HB (P := P) (ξ := ε * c₀ / 30) (by linarith) (by positivity)
  let T : ℝ := max (6 * J / (ε * c₀)) (J * n)
  have hT1 : 1 ≤ T := (by nlinarith : (1:ℝ) ≤ J * n).trans (le_max_right _ _)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let ν : ℝ := 1 / (4 * k)
  have hν : 0 < ν := by positivity
  obtain ⟨K₀, hK₀, habs⟩ := power_absorb 1 one_pos hν
  refine ⟨4 * k, max (max t₁ t₂) (max r₂ (max s₀ t₀)), hr₂.trans ((le_max_left _ _).trans
    (le_max_right _ _)), fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨ρ₁, ρ₂⟩, ρ₃, ρ₄, ρ₅⟩ := hρ
  have ρ1 : 1 ≤ ρ := hr₂.trans ρ₃
  have ρ0 : 0 < ρ := by linarith
  let N : ℝ := 31 + 120 * ρ
  have hN1 : 1 ≤ N := by simp only [N]; linarith
  let Λ : ℝ := M₀ + n + T ^ 4 + 1 / c + 2 ^ (4 * k)
  have T4 : 1 ≤ T ^ 4 := one_le_pow₀ hT1
  have c' : 0 < 1 / c := by positivity
  have two' : (0:ℝ) < 2 ^ (4 * k) := by positivity
  have hΛ : 1 ≤ Λ := by simp only [Λ]; linarith
  let Q : ℝ := 738 + 7 * N * J * K₀ + (4 * n + 4) ^ 2 * (2 * N + 5) * F
  have hQ1 : 0 ≤ 7 * N * J * K₀ := by positivity
  have hQ2 : 0 ≤ (4 * (n:ℝ) + 4) ^ 2 * (2 * N + 5) * F := by positivity
  have hQ : 0 ≤ Q := by simp only [Q]; linarith
  have hρΛ : 1 ≤ ρ * Λ := one_le_mul_of_one_le_of_one_le ρ1 hΛ
  refine ⟨ρ * Λ + Q, by linarith, ?_⟩
  intro S _ X A lam hA qs hlam s H z w hw hH hs
  have := X.prob
  have A1 : 1 ≤ A := hA.1
  have A0 : 0 < A := by linarith
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ A1
  have w0 : 0 < w := by linarith
  have wk : w ≤ w ^ (4 * k) := le_self_pow₀ hw (by omega)
  have wk1 : 1 ≤ w ^ (4 * k) := one_le_pow₀ hw
  -- the slope
  obtain ⟨⟨low, -, -, slope⟩, -, -, -⟩ := hφ S X ρ A ρ₁ hA
  obtain ⟨lam0, lam1⟩ := slope lam hlam
  have lamP : |lam * A| ≤ P := by
    rw [abs_of_nonneg (by positivity)]
    exact (le_div_iff₀ A0).1 lam1
  set κ := kappa X.speed lam with hκdef
  have κI : ρ * κ ≤ I * A := by
    have h1 := hκ S X ρ A (lam * A) ρ₂ hA lamP
    rwa [mul_div_cancel_right₀ _ A0.ne', div_le_iff₀ A0] at h1
  have hφ' : phi X.speed qs = lam * qs - κ := hlam.symm
  have κ0 : 0 ≤ κ := Ordinary.kappa_nn X lam
  -- the number of units
  set M := H / ρ with hMdef
  have hMρ : M * ρ = H := by rw [hMdef]; field_simp
  have hMΛ : Λ * w ^ (4 * k) ≤ M := by
    rw [hMdef, le_div_iff₀ ρ0]
    calc Λ * w ^ (4 * k) * ρ = ρ * Λ * w ^ (4 * k) := by ring
      _ ≤ (ρ * Λ + Q) * w ^ (4 * k) := by gcongr; linarith
      _ ≤ H := hH
  have hΛM : Λ ≤ M := (le_mul_of_one_le_right (by linarith) wk1).trans hMΛ
  have M1 : M₀ ≤ M := le_trans (by simp only [Λ]; linarith) hΛM
  have M2 : (n:ℝ) ≤ M := le_trans (by simp only [Λ]; linarith) hΛM
  have M3 : T ^ 4 ≤ M := le_trans (by simp only [Λ]; linarith) hΛM
  have M4 : w ≤ c * M := by
    have h1 : 1 / c * w ≤ M := le_trans (by
      calc 1 / c * w ≤ 1 / c * w ^ (4 * k) := by gcongr
        _ ≤ Λ * w ^ (4 * k) := by
          gcongr
          simp only [Λ]; linarith) hMΛ
    calc w = c * (1 / c * w) := by field_simp
      _ ≤ _ := by gcongr
  have M5 : (2 * w) ^ (4 * k) ≤ M := le_trans (by
    rw [mul_pow]
    gcongr
    simp only [Λ]; linarith) hMΛ
  have hM1 : 1 ≤ M := hM₀.trans M1
  have hM0 : 0 < M := by linarith
  have H0 : 0 < H := by rw [← hMρ]; positivity
  have hwH : w ≤ H := by
    calc w ≤ w ^ (4 * k) := wk
      _ ≤ Λ * w ^ (4 * k) := le_mul_of_one_le_left (by positivity) hΛ
      _ ≤ M * 1 := by linarith
      _ ≤ H := by rw [← hMρ]; gcongr
  -- the step of the grid and its scale
  let q := M ^ (1 / 4 : ℝ)
  have q0 : 0 < q := by positivity
  have q4 : q ^ 4 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have qT : T ≤ q := by
    by_contra h
    exact (pow_lt_pow_left₀ (not_le.1 h) q0.le four_ne_zero).not_ge (q4 ▸ M3)
  have q1 : 1 ≤ q := hT1.trans qT
  set m := H / n with hmdef
  have m0 : 0 < m := by positivity
  have hmn : H = n * m := by rw [hmdef]; field_simp
  have hρm : ρ ≤ m := by
    rw [hmdef, le_div_iff₀ n0, ← hMρ, mul_comm]
    gcongr
  obtain ⟨B, hBs, -⟩ := (hS S X m (ρ₄.trans hρm)).1
  have hAB : A ≤ B := Ordinary.scale_grows ρ0.le hρm hA hBs
  have hBq : B ≤ q ^ 2 * A := by
    have h1 := (hR S X ρ m A B ρ₅ hρm hA hBs).2.2
    rw [div_le_iff₀ A0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) A0.le)
    rw [← pow_mul, q4, div_le_iff₀ ρ0, hMρ]
    exact div_le_self H0.le (by linarith)
  let u := M ^ ν
  have u0 : 0 < u := by positivity
  have hu4 : u ^ (4 * k) = M := by
    simp only [u, ν]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    convert Real.rpow_one M using 2
    push_cast; field_simp
  have hu2 : 2 * w ≤ u :=
    (pow_le_pow_iff_left₀ (by positivity) u0.le (by omega : 4 * k ≠ 0)).1 (hu4 ▸ M5)
  have huk : u ^ k = q := by
    simp only [u, q, ν]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    congr 1
    field_simp
  let K := J * B * u ^ k
  have hK : 2 * K ≤ ε * c₀ / 3 * (M * A) := by
    have h1 : 6 * J ≤ q * (ε * c₀) := (div_le_iff₀ hεc).1 ((le_max_left _ _).trans qT)
    have h2 : K ≤ J * (q ^ 2 * A) * q := by simp only [K]; rw [huk]; gcongr
    have h3 : 6 * J * (q ^ 3 * A) ≤ q * (ε * c₀) * (q ^ 3 * A) := by gcongr
    calc 2 * K ≤ 6 * J * (q ^ 3 * A) / 3 := by linarith
      _ ≤ q * (ε * c₀) * (q ^ 3 * A) / 3 := by linarith
      _ = ε * c₀ / 3 * (q ^ 4 * A) := by ring
      _ = _ := by rw [q4]
  have hJm : J * u ^ k ≤ m := by
    rw [huk, hmdef, le_div_iff₀ n0]
    have h1 : J * n ≤ q := (le_max_right _ _).trans qT
    have h2 : q * q ≤ M := by
      rw [← q4]
      calc q * q = q ^ 2 * 1 := by ring
        _ ≤ q ^ 2 * q ^ 2 := by gcongr; exact one_le_pow₀ q1
        _ = _ := by ring
    calc J * q * n = J * n * q := by ring
      _ ≤ q * q := by gcongr
      _ ≤ M * 1 := by linarith
      _ ≤ H := by rw [← hMρ]; gcongr
  have m6 : 6 * m ≤ H := by rw [hmn]; gcongr
  have hs2 : 2 * m ≤ s := by linarith
  -- the region
  have hW : H * qs = M * A ^ 2 := by
    simp only [qs, hMdef]; ring
  let W := M * A ^ 2
  have W0 : 0 < W := by positivity
  let R := 4 * H + W
  have hG : W + 30 * R ≤ N * W := by
    have : H ≤ ρ * W := by
      rw [← hMρ]
      simp only [W]
      calc M * ρ = ρ * M * 1 := by ring
        _ ≤ ρ * M * A ^ 2 := by gcongr
        _ = _ := by ring
    simp only [R, N]
    linarith
  -- the three bounds
  have p₁ : X.law.real {ω | ¬ Near X s (4 * H) z W R ω} ≤ 738 * Real.exp (-w) :=
    (near_prob X (by linarith) (by linarith) (by simp only [R]; linarith) W0.le
      (by simp only [R]; linarith) (by simp only [R]; linarith)).trans (by
        gcongr
        simp only [R]; linarith)
  have p₂ (a : ℤ) : X.law.real (joinsNear X (s - 2 * m) m B (4 * n + 8) K (z + a * A ^ 2))ᶜ ≤
      J * Real.exp (-u) := hJ S X m B u _ _ (by linarith) hJm hBs (by linarith)
  have p₃ (i j : ℕ) (a : ℤ) (h : H ≤ ((j:ℝ) - i) * m) (hj : j < 4 * n + 4) :
      X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - (z + a * W)| ≤ W →
        CostsAtLeast X (s - 2 * m + i * m) (s - 2 * m + i * m + ((j:ℝ) - i) * m) x y
          (lam * |(x:ℝ) - y| - ((j:ℝ) - i) * m * κ - ε * c₀ / 6 * (M * A)) ω} ≤
        F * Real.exp (-w) := by
    have h1 : M ≤ ((j:ℝ) - i) * m / ρ := div_le_div_of_nonneg_right h ρ0.le
    have h2 : (0:ℝ) ≤ i * m := by positivity
    have h7 : ((j:ℝ) - i) * m / ρ ≤ 5 * M := by
      rw [div_le_iff₀ ρ0, mul_assoc, hMρ, hmn]
      have hj' : (j:ℝ) < 4 * n + 4 := by exact_mod_cast hj
      have hi' : (0:ℝ) ≤ i := Nat.cast_nonneg i
      calc ((j:ℝ) - i) * m ≤ 5 * n * m := by gcongr; linarith
        _ = _ := by ring
    have h8 : ε * c₀ / 30 * (((j:ℝ) - i) * m / ρ) * A ≤ ε * c₀ / 30 * (5 * M) * A := by gcongr
    have h9 := hT S X ρ A _ (s - 2 * m + i * m) (z + a * W) lam ρ₃ (M1.trans h1) hA
      (by linarith) lamP
    rw [div_mul_cancel₀ _ ρ0.ne'] at h9
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h9.trans ?_)
    · intro ω hω k
      refine hω fun x y hx => costs_mono (k x y (hx.trans ?_)) (by linarith)
      simp only [W]
      gcongr
    · gcongr
      exact M4.trans (by gcongr)
  have main := steep_union (X := X) (N := N) (N₂ := N * M) m0 hmn hn6 hs2 κ0 W0
    (by simp only [R]; linarith) hG A0 hAB rfl (by simp only [W]; ring) (by positivity)
    p₁ p₂ p₃
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (main.trans ?_)
  · intro ω hω k
    refine hω fun r f x y h1 h2 => ?_
    rw [hW] at h1
    have hh : H ≤ f - r := h1.2.2.1
    have hh0 : 0 < f - r := by linarith
    have e1 : (f - r) * (lam * |((x:ℝ) - y) / (f - r)| - (X.speed lam - X.speed 0)) =
        lam * |(x:ℝ) - y| - (f - r) * κ := by
      rw [abs_div, abs_of_pos hh0, hκdef, kappa]
      field_simp
    rw [e1]
    exact costs_mono (k r f x y h1) (steep_error hε hc₀ hM0 A0 ρ0 n0 hMρ rfl lam0 (hφ' ▸ low) κI
      hnI hK hh h2)
  -- the sum of the probabilities
  have habs' : M * Real.exp (-u) ≤ K₀ * Real.exp (-w) := by
    have h1 := habs M hM1
    rw [pow_one, one_mul] at h1
    refine h1.trans ?_
    gcongr
    change w ≤ 1 / 2 * u
    linarith
  have c₂ : ((cells (N * M)).card : ℝ) ≤ 7 * N * M := by
    have h1 := cells_card (R := N * M) (by positivity)
    have h2 : 1 ≤ N * M := one_le_mul_of_one_le_of_one_le hN1 hM1
    linarith
  have c₃ := cells_card (R := N) (by linarith)
  have q₂ : (cells (N * M)).card * (J * Real.exp (-u)) ≤ 7 * N * J * K₀ * Real.exp (-w) := by
    calc _ ≤ 7 * N * M * (J * Real.exp (-u)) := by gcongr
      _ = 7 * N * J * (M * Real.exp (-u)) := by ring
      _ ≤ 7 * N * J * (K₀ * Real.exp (-w)) := by gcongr
      _ = _ := by ring
  have q₃ : (4 * (n:ℝ) + 4) ^ 2 * (cells N).card * (F * Real.exp (-w)) ≤
      (4 * n + 4) ^ 2 * (2 * N + 5) * F * Real.exp (-w) := by
    rw [← mul_assoc]
    gcongr
  calc _ ≤ Q * Real.exp (-w) := by simp only [Q]; linarith
    _ ≤ _ := by gcongr; linarith

end TetrominoDeposition.Mix.Costs
