/-
Le Chen. Proof of L:mix-cost: the probability of the lower bound for all
paths of one window. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Few
import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Mix.PathCost.Tilted
import TetrominoDeposition.Cell.QuietCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Cell (quiet_at)
open Ordinary (scale_grows)

/-- The tilted bound without a tilt, for one pair of ages and one bin. -/
lemma pays_prob {S : Type*} [MeasurableSpace S] (X : Diagram S) {e h H B z K₀ K u : ℝ}
    (hH : 0 < H) (hh : H ≤ h) (h4 : h ≤ 5 * H) (hB : 1 ≤ B) (hK : 0 ≤ K₀) (hKK : 5 * K₀ ≤ K)
    (hu : 0 ≤ u)
    (P : X.law.real (paysTilted X e H B z 2 0 K₀ u (h / H))ᶜ ≤ Real.exp (-u)) :
    X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z| ≤ B ^ 2 →
      CostsAtLeast X e (e + h) x y (|(x:ℝ) - y| / B - K * (4 + u) * B) ω} ≤ Real.exp (-u) := by
  have := X.prob
  have hB0 : 0 < B := by linarith
  refine le_trans ?_ P
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.2 fun a => quiet_at X.clocks.1 a (X.physical e),
    ae_all_iff.2 fun a => quiet_at X.clocks.1 a (X.physical (e + h))] with ω q₁ q₂ hbad hgood
  refine hbad fun x y hx w hw q V hp => ?_
  obtain ⟨cs, hrun⟩ := (Bins.piece_iff_runs hw q₁ q₂).1 ⟨V, hp⟩
  have eh : h / H * H = h := div_mul_cancel₀ _ hH.ne'
  have M1 : 1 ≤ h / H := (one_le_div hH).2 hh
  have M5 : h / H ≤ 5 := (div_le_iff₀ hH).2 h4
  have h1 := (hgood cs y x q (by rw [pathOn, eh]; exact hrun) (hx.trans (by
    have : B ^ 2 ≤ h / H * B ^ 2 := le_mul_of_one_le_left (by positivity) M1
    linarith)) 0 (by simp)).1
  rw [zero_mul, zero_div, zero_sub, eh] at h1
  rw [add_sub_cancel_left]
  have h2 : K₀ * (h / H + u) ≤ K * (4 + u) := by nlinarith
  have h3 : |(y:ℝ) - x| / B ^ 2 * B = |(x:ℝ) - y| / B := by
    rw [abs_sub_comm]; field_simp
  have h4 := mul_le_mul_of_nonneg_right h1 hB0.le
  rw [neg_mul, div_mul_cancel₀ _ hB0.ne', sub_mul, h3] at h4
  have h5 := mul_le_mul_of_nonneg_right h2 hB0.le
  linarith

theorem fewLower (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HD : UniformDisplacement.{v}) (HJ : UniformJoins.{v}) : FewLower.{v} := by
  obtain ⟨U, _, t₁, hU, -, ht₁, hT⟩ := PathCost.uniformCostTilted HS HP HD 0 le_rfl
  obtain ⟨k, hk, hJk⟩ := HJ
  obtain ⟨J, hJ1, hJ⟩ := hJk 32 (by norm_num)
  obtain ⟨_, _, s₀, -, -, hs₀, hS⟩ := HS
  obtain ⟨_, _, _, t₀, -, -, -, -, ht₀, hR⟩ := HP
  obtain ⟨Z, hZ, hsum⟩ := level_sum
  let K₀ := U * (1 + Real.log 2)
  have hK₀ : 0 ≤ K₀ := by
    have := Real.log_nonneg one_le_two
    simp only [K₀]; positivity
  let K := 5 * K₀
  have hK : 0 ≤ K := by positivity
  obtain ⟨C₁, hC₁, paid⟩ := level_paid k (L := 5 * K + 2 * J) (by positivity)
  obtain ⟨C₂, hC₂, small⟩ := level_paid k (L := 756 * J) (by positivity)
  let C := max (max C₁ C₂) (max (max t₁ (6 * s₀)) (max (6 * t₀) ((J + 784) * Z + 738)))
  have c₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have c₃ : t₁ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have c₄ : 6 * s₀ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have c₅ : 6 * t₀ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have c₆ : (J + 784) * Z + 738 ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC : 1 ≤ C := hC₁.trans c₁
  refine ⟨2 * k, C, hC, fun S _ X s H B z w hw hH hB hs => ?_⟩
  have := X.prob
  have hw2 : 1 ≤ w ^ (2 * k) := one_le_pow₀ hw
  have CH : C ≤ H := (le_mul_of_one_le_right (by linarith) hw2).trans hH
  have H1 : 1 ≤ H := hC.trans CH
  have wH : w ≤ H := by
    have h1 : w ≤ w ^ (2 * k) := le_self_pow₀ hw (by omega)
    have h2 : w ^ (2 * k) ≤ C * w ^ (2 * k) := le_mul_of_one_le_left (by positivity) hC
    linarith
  have hB1 : 1 ≤ B := hB.1
  have hB0 : 0 < B := by linarith
  have hBH : B ^ 2 ≤ H := by
    have h1 := ((hS S X H (by linarith)).2 B hB).2
    calc B ^ 2 ≤ Real.sqrt H ^ 2 := by gcongr
      _ = H := Real.sq_sqrt (by linarith)
  obtain ⟨A', hA', -⟩ := (hS S X (H / 6) (by linarith)).1
  have hA1 : 1 ≤ A' := hA'.1
  have hA0 : 0 < A' := by linarith
  have hAB : A' ≤ B := scale_grows (by linarith) (by linarith) hA' hB
  have hBA : B ^ 2 ≤ 32 * A' ^ 2 := by
    have h1 := (hR S X (H / 6) H A' B (by linarith) (by linarith) hA' hB).2.2
    rw [show H / (H / 6) = 6 by field_simp, div_le_iff₀ hA0] at h1
    calc B ^ 2 ≤ (Real.sqrt 6 * A') ^ 2 := by gcongr
      _ = 6 * A' ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ _ := by gcongr; norm_num
  let L := cells (121 * H)
  -- the levels of all bins of the window fit in the mesh
  have fits : ∀ c ∈ L, J * level w c ^ k ≤ H / 6 := by
    intro c hc
    have h1 : |(c:ℝ)| ≤ 121 * H + 2 := by
      have h2 : |c| ≤ ⌊121 * H⌋ + 2 := abs_le.2 (Finset.mem_Icc.1 hc)
      have h3 := Int.floor_le (121 * H)
      have h4 : ((|c| : ℤ) : ℝ) ≤ ((⌊121 * H⌋ + 2 : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h4
      linarith
    have h2 : level w c ≤ w + 2 * Real.log (6 + 125 * H) := by
      have : Real.log (2 + |(c:ℝ)|) ≤ Real.log (6 + 125 * H) :=
        Real.log_le_log (by positivity) (by linarith)
      unfold level
      linarith
    have h3 := small w (125 * H) hw (by linarith)
    have h4 : C₂ * w ^ (2 * k) ≤ H := le_trans (by gcongr) hH
    have h5 : 0 ≤ level w c := by linarith [level_ge (w := w) c]
    have h6 : 756 * J * level w c ^ k ≤ 756 * J * (w + 2 * Real.log (6 + 125 * H)) ^ k := by
      gcongr
    linarith
  let age : ℕ → ℝ := fun i => s - 2 * (H / 6) + i * (H / 6)
  have age0 (i : ℕ) : 0 ≤ age i := by
    have : (0:ℝ) ≤ i * (H / 6) := by positivity
    simp only [age]; linarith
  let N : Set S := {ω | ¬ Near X s (4 * H) z (B ^ 2) (4 * H) ω}
  let E₁ : ℤ → Set S := fun c => (joinsNear X (s - 2 * (H / 6)) (H / 6) A' 32
    (J * A' * level w c ^ k) (z + c * B ^ 2))ᶜ
  let E₂ : (ℕ × ℕ) → ℤ → Set S := fun p c => {ω | H ≤ ((p.2:ℝ) - p.1) * (H / 6) ∧
    ¬ ∀ x y : ℤ, |(x:ℝ) - (z + c * B ^ 2)| ≤ B ^ 2 →
      CostsAtLeast X (age p.1) (age p.1 + ((p.2:ℝ) - p.1) * (H / 6)) x y
        (|(x:ℝ) - y| / B - K * (4 + level w c) * B) ω}
  let I := Finset.range 28 ×ˢ Finset.range 28
  have b₁ : ∀ c ∈ L, X.law.real (E₁ c) ≤ J * Real.exp (-level w c) := fun c hc =>
    hJ S X (H / 6) A' (level w c) _ _ (hw.trans (level_ge c)) (fits c hc) hA' (by linarith)
  have b₂ : ∀ p ∈ I, ∀ c ∈ L, X.law.real (E₂ p c) ≤ Real.exp (-level w c) := by
    rintro ⟨i, j⟩ hp c -
    have hu : 1 ≤ level w c := hw.trans (level_ge c)
    by_cases h : H ≤ ((j:ℝ) - i) * (H / 6)
    · have hj : (j:ℝ) ≤ 28 := by
        have := (Finset.mem_product.1 hp).2
        exact_mod_cast (Finset.mem_range.1 this).le
      have h5 : ((j:ℝ) - i) * (H / 6) ≤ 5 * H := by
        have : (0:ℝ) ≤ i := by positivity
        nlinarith
      have h6 := (hT S X H B (age i) (level w c) (((j:ℝ) - i) * (H / 6) / H) (by linarith) hB
        (age0 i) hu ((one_le_div (by linarith)).2 h)).1 2 (z + c * B ^ 2) one_le_two
      refine (measureReal_mono ?_).trans (pays_prob X (by linarith) h h5 hB1 hK₀ le_rfl
        (by linarith) h6)
      rintro ω ⟨-, hω⟩
      exact hω
    · have e : E₂ (i, j) c = ∅ := eq_empty_of_forall_notMem fun ω hω => h hω.1
      rw [e, measureReal_empty]
      positivity
  have b₀ : X.law.real N ≤ 738 * Real.exp (-w) :=
    (near_prob X (by linarith) (by linarith) (by linarith) (by positivity) (by linarith)
      le_rfl).trans (by gcongr; linarith)
  have incl : {ω | ¬ ∀ (r f : ℝ) (x y : ℤ), InWindow s H (B ^ 2) z r f x y →
      CostsAtLeast X r f x y (-(C * w ^ (2 * k) * B)) ω} ⊆
      N ∪ ((⋃ c ∈ L, E₁ c) ∪ ⋃ p ∈ I, ⋃ c ∈ L, E₂ p c) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨n₀, n₁, n₂⟩ := hno
    refine hω fun r f x y hin => ?_
    refine fewLower_of (X := X) (K := K) (J := J) (C := C) (k := k) H1 hB1 hAB hBA hs hw hk
      (by linarith) hK (not_not.1 n₀) (fun c hc => ?_) (fun i j hi hj hij c hc => ?_)
      (fun θ hθ => (paid w θ hw hθ).trans (by gcongr)) hin
    · by_contra h
      exact n₁ (mem_biUnion hc h)
    · by_contra h
      exact n₂ (mem_biUnion (x := (i, j)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hi, hj⟩))
        (mem_biUnion hc ⟨hij, h⟩))
  have cI : (I.card : ℝ) = 784 := by simp [I]
  calc _ ≤ X.law.real (N ∪ ((⋃ c ∈ L, E₁ c) ∪ ⋃ p ∈ I, ⋃ c ∈ L, E₂ p c)) := measureReal_mono incl
    _ ≤ X.law.real N + (X.law.real (⋃ c ∈ L, E₁ c) + X.law.real (⋃ p ∈ I, ⋃ c ∈ L, E₂ p c)) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 738 * Real.exp (-w) + (J * (Z * Real.exp (-w)) + 784 * (Z * Real.exp (-w))) := by
        refine add_le_add b₀ (add_le_add ?_ ?_)
        · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum b₁).trans ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum w L) (by linarith)
        · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p hp =>
            (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (b₂ p hp)).trans
              (hsum w L))).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, cI]
    _ = ((J + 784) * Z + 738) * Real.exp (-w) := by ring
    _ ≤ C * Real.exp (-w) := by gcongr

end TetrominoDeposition.Mix.Costs
