/-
Le Chen. Towards L:mix-grid: the lower bound of E:mix-47 for one pair of
ages, from E:mix-45 on bins of the width of the scale of their distance, and the range of the
velocities. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.GridLevel
public import TetrominoDeposition.Mix.ScaleTarget
import TetrominoDeposition.Mix.TiltedShape

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.GridCost

open Ages (Diagram)
open Shells.Dual (phi values)

universe v

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Every path between sites within w of z over [e, e + h] costs at least c h φ up to an error on
the scale B. Here l stands for log m. -/
def paid (e h B z w c E l : ℝ) : Set S :=
  {ω | ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e h ω cs x y q → |(x:ℝ) - z| ≤ w → |(y:ℝ) - z| ≤ w →
    c * (h * phi X.speed (((x:ℝ) - y) / h)) - E * B * l ≤ pathCost X h q}

theorem pair_lower (hS : UniformScale.{v}) (hW : UniformPowerRatio.{v})
    (hC : UniformCostLower.{v}) :
    ∃ (c E : ℝ) (r₀ : ℕ → ℝ), 0 < c ∧ 1 ≤ E ∧ (∀ m, 1 ≤ r₀ m) ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A : ℝ), 3 ≤ m → r₀ m ≤ r →
        IsScale X r A →
        (∀ q : ℝ, |q| ≤ 2 * m ^ 2 * A ^ 2 / r → BddAbove (values X.speed q)) ∧
        ∀ h B e z : ℝ, r ≤ h → IsScale X h B → 0 ≤ e →
          X.law.real (paid X e h B z (m ^ 2 * A ^ 2) c E (Real.log m))ᶜ ≤
            Real.exp (-(20 * Real.log m)) := by
  classical
  have hsmall := TiltedParts.velocity_small hW
  obtain ⟨_, _, s₀, _, _, _, hS⟩ := hS
  obtain ⟨a, b, R, t₀, ha, -, hb, hR, ht₀, hW⟩ := hW
  obtain ⟨L, K, t₁, hL, hK, ht₁, hC⟩ := hC
  obtain ⟨T, hT₁, hT, hsmall⟩ := hsmall (max (max s₀ t₀) t₁) (ht₁.trans (le_max_right _ _))
  have hTs : s₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTt : t₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTu : t₁ ≤ T := (le_max_right _ _).trans hT
  have hR₀ : 0 < R := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 5 * R ^ 2 := ⟨_, rfl⟩
  have hQ₁ : 1 ≤ Q := by rw [hQ]; linarith [one_le_pow₀ hR (n := 2)]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 22 + Real.log Q := ⟨_, rfl⟩
  have hU₁ : 1 ≤ U := by linarith [Real.log_nonneg hQ₁]
  have hr : ∀ m : ℕ, ∃ r₀ : ℝ, T ≤ r₀ ∧ (3 ≤ m → ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (r A B : ℝ), r₀ ≤ r → IsScale X T B → IsScale X r A →
        A ^ 2 / r ≤ 1 / (4 * m ^ 2) * (B ^ 2 / T)) := fun m => by
    by_cases hm : 3 ≤ m
    · have hm₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      obtain ⟨r₀, h₁, h₂⟩ := hsmall (1 / (4 * m ^ 2)) (by positivity)
      exact ⟨r₀, h₁, fun _ => h₂⟩
    · exact ⟨T, le_rfl, fun h => absurd h hm⟩
  choose r₀ hr₀ hvel using hr
  refine ⟨L⁻¹, K * U, r₀, by positivity, one_le_mul_of_one_le_of_one_le hK hU₁,
    fun m => hT₁.trans (hr₀ m), ?_⟩
  intro S _ X m r A hm hrm hA
  have := X.prob
  have hrat : Ratios (IsScale X) a b R t₀ := fun r t A B => hW S X r t A B
  obtain ⟨F, hF⟩ := (hS S X T hTs).1.exists
  have hF₀ : 0 < F := by linarith [hF.1]
  have hT₀ : 0 < T := by linarith
  have hTr : T ≤ r := (hr₀ m).trans hrm
  have hrp : 0 < r := by linarith
  have hA₀ : 0 < A := by linarith [hA.1]
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm₀ : (0:ℝ) < m := by linarith
  have hv : 2 * m ^ 2 * A ^ 2 / r ≤ F ^ 2 / (2 * T) := by
    have h₁ := mul_le_mul_of_nonneg_left (hvel m hm S X r A F hrm hF hA)
      (by positivity : (0:ℝ) ≤ 2 * m ^ 2)
    calc _ = 2 * m ^ 2 * (A ^ 2 / r) := by ring
      _ ≤ _ := h₁
      _ = _ := by field_simp; norm_num
  obtain ⟨hfin, hpays⟩ := hC S X T F hTu hF
  have hhalf : F ^ 2 / (2 * T) ≤ F ^ 2 / T :=
    div_le_div_of_nonneg_left (by positivity) hT₀ (by linarith)
  refine ⟨fun q hq => hfin q (hq.trans (hv.trans hhalf)), ?_⟩
  intro h B e z hrh hB he
  have hh : 0 < h := by linarith
  have hB₀ : 0 < B := by linarith [hB.1]
  have hl := one_le_log hm
  have hAB := pow_le_pow_left₀ hA₀.le (scale_le hrat ha hR ht₀ (hTt.trans hTr) hrh hA hB) 2
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = U * Real.log m := ⟨_, rfl⟩
  have hu₁ : 1 ≤ u := by rw [hu]; exact one_le_mul_of_one_le_of_one_le hU₁ hl
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = ⌈(m:ℝ) ^ 2 * R ^ 2⌉₊ := ⟨_, rfl⟩
  have hG₁ : (m:ℝ) ^ 2 * R ^ 2 ≤ G := by rw [hG]; exact Nat.le_ceil _
  let P : ℤ → Set S := fun a => paysVelocity X e h B (z + a * B ^ 2) (F ^ 2 / (2 * T)) L K u
  have hsub : (paid X e h B z (m ^ 2 * A ^ 2) L⁻¹ (K * U) (Real.log m))ᶜ ⊆
      ⋃ a ∈ Finset.Icc (-(G:ℤ)) G, (P a)ᶜ := by
    intro ω hω
    by_contra hn
    refine hω fun cs x y q hq hx hy => ?_
    have hy' : |(y:ℝ) - z| ≤ G * B ^ 2 := by
      refine hy.trans ?_
      calc (m:ℝ) ^ 2 * A ^ 2 ≤ m ^ 2 * (R * B) ^ 2 := by gcongr
        _ = m ^ 2 * R ^ 2 * B ^ 2 := by ring
        _ ≤ _ := by gcongr
    obtain ⟨a, ha, ha'⟩ := near_bin (by positivity) hy'
    have hP : ω ∈ P a := by
      by_contra h₁
      exact hn (mem_iUnion₂.2 ⟨a, ha, h₁⟩)
    have hxy : |(x:ℝ) - y| ≤ F ^ 2 / (2 * T) * h := by
      have h₁ := abs_sub_le (x:ℝ) z y
      rw [abs_sub_comm z] at h₁
      rw [div_le_iff₀ hrp] at hv
      calc |(x:ℝ) - y| ≤ 2 * m ^ 2 * A ^ 2 := by linarith
        _ ≤ _ := hv
        _ ≤ _ := by gcongr
    have h₂ := hP cs x y q hq ha' hxy
    refine le_trans (le_of_eq ?_) h₂
    rw [hu]
    ring
  have hcard : ((Finset.Icc (-(G:ℤ)) G).card : ℝ) ≤ Q * m ^ 2 := by
    have h₁ : (1:ℝ) ≤ m ^ 2 * R ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm₁) (one_le_pow₀ hR)
    have h₂ : (G:ℝ) < m ^ 2 * R ^ 2 + 1 := by rw [hG]; exact Nat.ceil_lt_add_one (by linarith)
    rw [card_bins, hQ]
    linarith
  calc _ ≤ X.law.real (⋃ a ∈ Finset.Icc (-(G:ℤ)) G, (P a)ᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a ∈ Finset.Icc (-(G:ℤ)) G, X.law.real (P a)ᶜ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ Finset.Icc (-(G:ℤ)) G, Real.exp (-u) := Finset.sum_le_sum fun a _ =>
        hpays h B e _ u (hTu.trans (hTr.trans hrh)) hB he hu₁
    _ ≤ Q * m ^ 2 * Real.exp (-u) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (Real.log Q + 2 * Real.log m - u) := by
        have h₁ : (m:ℝ) ^ 2 = Real.exp (2 * Real.log m) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hm₀]; norm_cast
        rw [h₁, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h₁ : Real.log Q ≤ Real.log Q * Real.log m :=
          le_mul_of_one_le_right (Real.log_nonneg hQ₁) hl
        rw [hu, hU]
        linarith

end TetrominoDeposition.Mix.GridCost
