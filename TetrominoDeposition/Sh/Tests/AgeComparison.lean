/-
Le Chen. E:sh-equilibrium-6 for two comparable ages on shared recent clocks, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Tests.AgeInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest Cell.Competition

lemma age_price {S T A K c Δ C : ℝ} {k : ℕ}
    (hS : 1 ≤ S) (hs : S ≤ T) (ha : 1 < A) (ht : T ≤ A*S) (hK : 1 ≤ K) (hc : 0 < c)
    (hk : (k : ℝ) ≤ 73*T+1) (hC : 600 ≤ C) (hC' : 1200*K*A^2 ≤ C)
    (i : ℤ) (w β z : ℝ) :
    let q := K * (1+T) * Real.exp (-(c*(Δ/(16*A))^2*T))
    (({i,i+1} : Finset ℤ).card : ℝ) * ({w,β,z} : Finset ℝ).card * q +
      ((near i k).card : ℝ) * ({w,z} : Finset ℝ).card * q ≤
        C * (1+S)^C * Real.exp (-(c/(16*A)^2*S*Δ^2)) := by
  intro q
  have h1 : (({i,i+1} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have h2 : (({w,β,z} : Finset ℝ).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
  have h3 : (({w,z} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hn : ((near i k).card : ℝ) = 8*k+3 := by
    have : (near i k).card = 8*k+3 := by rw [near, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  have he : c/(16*A)^2*S*Δ^2 ≤ c*(Δ/(16*A))^2*T := by
    rw [show c / (16*A)^2 * S * Δ^2 = c*(Δ/(16*A))^2*S by ring]
    gcongr
  have hp : (1+T)^2 ≤ A^2*(1+S)^C := by
    calc
      _ ≤ (A*(1+S))^2 := by gcongr <;> linarith
      _ = A^2*(1+S)^2 := mul_pow _ _ _
      _ ≤ _ := by
        rw [← Real.rpow_natCast (1+S) 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by push_cast; linarith)) (sq_nonneg _)
  rw [hn,← add_mul]
  have hx : 2*3 + (8*(k:ℝ)+3)*2 ≤ 1200*(1+T) := by linarith
  have ht0 : 0 < T := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  calc
    _ ≤ (2*3 + (8*(k:ℝ)+3)*2)*q := by gcongr
    _ ≤ 1200*(1+T)*q := by gcongr
    _ = 1200*K*(1+T)^2*Real.exp (-(c*(Δ/(16*A))^2*T)) := by unfold q; ring
    _ ≤ 1200*K*(A^2*(1+S)^C)*Real.exp (-(c/(16*A)^2*S*Δ^2)) := by gcongr
    _ = 1200*K*A^2*(1+S)^C*Real.exp (-(c/(16*A)^2*S*Δ^2)) := by ring
    _ ≤ _ := by gcongr

theorem twoAge : TwoAge.{u} := by
  intro h A hA
  obtain ⟨V,hV⟩ := h.growth.2.1
  obtain ⟨K,c,hK,hc,hc1,H⟩ := bounds h (V:=V) fun Ω _ P _ N hn => (hV Ω P N hn).1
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
    have ev : v = V := (hV Ω P N hn).1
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
        (age_price s₁ s₂ hA ht hK hc hku hC hC' i w β z))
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

end TetrominoDeposition.Sh.AnchorTest
