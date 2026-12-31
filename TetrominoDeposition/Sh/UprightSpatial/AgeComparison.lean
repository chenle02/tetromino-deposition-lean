/- Le Chen. I5, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/AgeComparison.lean and
SpatialLevels.lean. -/
module

public import TetrominoDeposition.Sh.UprightSpatial.AgeInput
import TetrominoDeposition.Sh.Tests.AgeComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest Cell.Competition

/-- The two slopes use the same clocks up to the shorter horizon.
Either one may run longer. -/
def ComparisonWith (A C c : ℝ) : Prop :=
  ∀ (t l₁ l₂ : Time), let S := min l₁ l₂; let T := max l₁ l₂
  1 ≤ S → (T : ℝ) ≤ A*S → T ≤ t → ∀ (i : ℤ) (w β z : ℝ), -(1/2) ≤ w → w < β → β < z → z ≤ 1/2 →
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
    ∃ F : Set ClockField, IsLocal (box t T i (C * T)) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let v := Growth.speed P N
        Δ ≤ min (β - w) (z - β) * (secant v β z - secant v w β) →
          (∀ᵐ ω ∂P, bond (N ω) t l₂ z i < bond (N ω) t l₁ w i →
            fieldOf (N ω) full ∈ F) ∧
          P.real {ω | fieldOf (N ω) full ∈ F} ≤
            C * (1+(S:ℝ))^C * Real.exp (-(c * S * Δ^2))

theorem twoAge (h : UprightGrowth.{u}) (A : ℝ) (hA : 1 < A) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ComparisonWith.{u} A C c := by
  obtain ⟨V,hV,_,_⟩ := h.2.1
  have speed_eq : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Growth.speed P N = V :=
    fun Ω _ P _ N hn => funext (hV.2.2.2 Ω P N hn).1
  obtain ⟨K,c,hK,hc,hc1,H⟩ := bounds h speed_eq
  let C := 600 + 1200*K*A^2
  have hC : 600 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC' : 1200*K*A^2 ≤ C := le_add_of_nonneg_left (by norm_num)
  have hA0 : 0 < A := by linarith
  refine ⟨C,c/(16*A)^2,by linarith,by positivity,?_⟩
  intro t l₁ l₂ S T hS ht hT i w β z hw₀ hw hz hz₁ Δ hΔ hΔ₁
  have hST : S ≤ T := min_le_max
  have s₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
  have s₂ : (S:ℝ) ≤ T := by exact_mod_cast hST
  have t₁ : (1:ℝ) ≤ T := s₁.trans s₂
  let D := box t T i (C*T)
  by_cases big : 1 ≤ (S:ℝ)*Δ
  · let k := ⌈73*(T:ℝ)⌉₊
    have hkl : 73*(T:ℝ) ≤ k := Nat.le_ceil _
    have hku : (k:ℝ) ≤ 73*T+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hrad : 8*(k:ℝ)+1 ≤ C*T := by
      linarith only [hku,t₁,mul_le_mul_of_nonneg_right hC T.coe_nonneg]
    have hD {j : ℤ} (hj : j ∈ near i k) (p : Tag)
        (hp : p.1 ∈ Finset.Icc (j-4*k) (j+4*k)) : Ioc (t-T) t ⊆ D p := by
      intro r hr
      rw [near, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc] at hp
      have h₁ : ((i:ℝ) - (8*k+1)) ≤ p.1 := by
        exact_mod_cast (show i-(8*(k:ℤ)+1) ≤ p.1 by omega)
      have h₂ : (p.1:ℝ) ≤ i + (8*k+1) := by
        exact_mod_cast (show p.1 ≤ i+(8*(k:ℤ)+1) by omega)
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hr⟩
    have hb : 0 < Δ/(16*A) := by positivity
    have hb' : Δ/(16*A) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hu : ∀ a ∈ ({w,β,z} : Finset ℝ), |a| ≤ 1/2 := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith
    have hv : ∀ a ∈ ({w,z} : Finset ℝ), |a| ≤ 1/2 := by
      intro a ha
      exact hu a (by simp at ha ⊢; tauto)
    have er : t-(t-S) = S := tsub_tsub_cancel_of_le (hST.trans hT)
    have hr : (((t-S)-(t-T) : Time) : ℝ) ≤ T := by
      exact_mod_cast ((tsub_le_tsub_right (tsub_le_self : t-S ≤ t) (t-T)).trans_eq
        (tsub_tsub_cancel_of_le hT))
    obtain ⟨F,hF,f,pf⟩ := group_test H t₁ hb hb' (tsub_le_self : t-S ≤ t)
      (by rw [er]; exact s₂) {i,i+1} _ hu k hkl (A:=D) fun j hj p hp =>
        (Ioc_subset_Ioc_left (tsub_le_tsub_left hST t)).trans
          (hD (near_one hj (Finset.mem_Icc.mpr (by omega))) p hp)
    obtain ⟨G,hG,g,pg⟩ := group_test H t₁ hb hb' (tsub_le_tsub_left hST t)
      hr (near i k) _ hv k hkl (A:=D) fun _ hj p hp =>
        (Ioc_subset_Ioc_right tsub_le_self).trans (hD hj p hp)
    refine ⟨F ∪ G,hF.union hG,?_⟩
    intro Ω _ P _ N hn v hgap
    have ev : v = V := speed_eq Ω P N hn
    rw [ev] at hgap
    constructor
    · filter_upwards [(depth_and_good hn).2] with ω hω ht'
      by_contra hno
      have h₁ := f _ hω (fun e => hno (.inl e))
      rw [er] at h₁
      have h₂ := g _ hω (fun e => hno (.inr e))
      have he : Δ / (16*A) * (T:ℝ) ≤ S*Δ/16 :=
        (mul_le_mul_of_nonneg_left ht hb.le).trans_eq (by field_simp)
      have a₁ : l₁ = S ∨ l₁ = T := by
        rcases le_total l₁ l₂ with e|e
        · exact Or.inl (min_eq_left e).symm
        · exact Or.inr (max_eq_left e).symm
      have a₂ : l₂ = S ∨ l₂ = T := by
        rcases le_total l₁ l₂ with e|e
        · exact Or.inr (max_eq_right e).symm
        · exact Or.inl (min_eq_right e).symm
      exact ht'.not_ge (age_order hω hST hw hz (by linarith) big hgap he h₁
        (fun y hy a ha => (h₂ y hy a ha).2) a₁ a₂)
    · exact (measureReal_union_le _ _).trans ((add_le_add (pf Ω P N hn) (pg Ω P N hn)).trans
        (AnchorTest.age_price s₁ s₂ hA ht hK hc hku hC hC' i w β z))
  · refine ⟨univ,⟨univ,MeasurableSet.univ,rfl⟩,?_⟩
    intro Ω _ P _ N hn v _
    refine ⟨ae_of_all _ fun _ _ => mem_univ _,measureReal_le_one.trans ?_⟩
    have hcc : c/(16*A)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hs : c/(16*A)^2 * S * Δ^2 ≤ 1 := by
      calc
        _ ≤ 1 * (S:ℝ) * Δ^2 := by gcongr
        _ = (S*Δ)*Δ := by ring
        _ ≤ 1*1 := by gcongr; exact le_of_not_ge big
        _ = 1 := one_mul _
    rw [Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hs).trans (Real.exp_one_lt_three.le.trans
      ((show 3 ≤ C by linarith).trans (le_mul_of_one_le_right (by linarith)
        (Real.one_le_rpow (by simp) (by linarith)))))

end TetrominoDeposition.Sh.Upright.BarTest
