/-
Le Chen. Separated secants of the sticky speed for every scale b in
(0,1], with constants before the fraction, from the common modulus of the derivative and the
common gap. Book, Chapter 19 (choice of slopes in L:mix-cover) and Chapter 14
(P:power-secants). The calculus is that of `Ages/SecantLevels` and `Ages/SecantStep`.
-/
module

public import TetrominoDeposition.Mix.GapTarget
public import TetrominoDeposition.Mix.ModulusTarget
public import TetrominoDeposition.Ages.SecantLevels
import TetrominoDeposition.Ages.SecantStep
import TetrominoDeposition.Ages.SecantPowers
import TetrominoDeposition.Speed.RandomSlopeZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix

open Ages Ages.Diagram

universe v

/-- The slopes for one scale b. The band h lies in the band of the modulus and in that of the gap, and
is at most 1/2. The constants are those of `secant_constant` at A = c h^(q-1). -/
lemma scale_secants {S : Type v} [MeasurableSpace S] (X : Diagram S) {a γ M cap ξ q c C h P k b : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hcap : 0 < cap) (hc : 0 < c)
    (hm : ∀ u : ℝ, |u| ≤ a → DifferentiableAt ℝ X.speed u ∧
      ∀ v : ℝ, |v| ≤ a → |deriv X.speed u - deriv X.speed v| ≤ M * |u-v|^γ)
    (hg : X.SpeedGap cap ξ q c C) (h0 : 0 < h) (ha : h ≤ a) (hk : h ≤ cap) (h2 : h ≤ 1/2)
    (hb : b ∈ Ioc (0:ℝ) 1)
    (he : ∀ j : ℕ, let r := secantLevel (c*h^(q-1)*b^(q-1)) j
      let L := (r/(8*M))^γ⁻¹
      k * b^P * (2:ℝ)^(-P*j) ≤ L * (r/8 * L)) :
    ∃ u β : ℕ → ℝ, ∀ j : ℕ,
      let x := u (j + 1)
      let y := β j
      let z := u j
      let K := fun s : ℝ => X.speed s - X.speed 0
      let left := (K y - K x) / (y - x)
      let right := (K z - K y) / (z - y)
      0 < x ∧ x < y ∧ y < z ∧ z ≤ b / 2 ∧
        k * b ^ P * (2 : ℝ) ^ (-(P * j)) ≤ min (y - x) (z - y) * (right - left) := by
  let K := fun s : ℝ => X.speed s - X.speed 0
  let U := h*b
  have hU : 0 < U := mul_pos h0 hb.1
  have hUh : U ≤ h := mul_le_of_le_one_right h0.le hb.2
  have hU2 : U ≤ b/2 := by
    calc h*b ≤ 1/2*b := mul_le_mul_of_nonneg_right h2 hb.1.le
      _ = b/2 := by ring
  have band (x : ℝ) (hx : x ∈ Icc 0 U) : |x| ≤ a := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans (hUh.trans ha)
  have hd : ∀ x ∈ Icc 0 U, DifferentiableAt ℝ K x :=
    fun x hx => (hm x (band x hx)).1.sub_const _
  have hD (x : ℝ) : deriv K x = deriv X.speed x := deriv_sub_const _
  have hv : ConvexOn ℝ (Icc 0 U) K :=
    ((Speed.speed_convex X).subset (subset_univ _) (convex_Icc _ _)).sub (concaveOn_const _ (convex_Icc _ _))
  -- slope zero is a minimum in the band of the gap
  have hz : deriv K 0 = 0 := by
    have hl : IsLocalMin K 0 := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hcap) hcap] with x hx
      have := hg.2 x (abs_le.2 hx)
      have h₁ : 0 ≤ c*|x|^q := by positivity
      change X.speed 0 - X.speed 0 ≤ X.speed x - X.speed 0
      linarith
    exact hl.deriv_eq_zero
  -- the derivative at the end of the band
  have hr : 0 < c*h^(q-1)*b^(q-1) := by
    have := hb.1
    positivity
  have hend : c*h^(q-1)*b^(q-1) ≤ deriv K U := by
    have h₁ := hg.2 U (by rw [abs_of_pos hU]; exact hUh.trans hk)
    rw [abs_of_pos hU] at h₁
    have h₂ := hv.slope_le_deriv (left_mem_Icc.2 hU.le) (right_mem_Icc.2 hU.le) hU
      (hd U (right_mem_Icc.2 hU.le))
    rw [slope_def_field] at h₂
    refine le_trans ?_ h₂
    rw [le_div_iff₀ (by linarith)]
    have h₃ : c*h^(q-1)*b^(q-1)*(U-0) = c*U^q := by
      have e : U^q = U^(q-1)*U := by
        rw [← Real.rpow_add_one hU.ne',sub_add_cancel]
      rw [e,Real.mul_rpow h0.le hb.1.le]
      ring
    rw [h₃]
    change c*U^q ≤ X.speed U - X.speed 0 - (X.speed 0 - X.speed 0)
    linarith
  obtain ⟨u,β,hj⟩ := secant_levels hv hd hU hz hr hend
  refine ⟨u,β,fun j => ?_⟩
  obtain ⟨w,hx,hxy,hyw,hwz,ht,h₁,h₂,h₃,h₄⟩ := hj j
  refine ⟨hx,hxy,hyw.trans hwz,ht.trans hU2,?_⟩
  rw [← neg_mul]
  refine (he j).trans ?_
  exact secant_step hv hd (fun t ht s hs => by
      rw [hD,hD]
      exact (hm t (band t ht)).2 s (band s hs))
    (hUh.trans (h2.trans (by norm_num))) hM hγ (secantLevel_mem hr j).1
    hx hxy hyw hwz ht h₁ h₂ h₃ h₄

/-- The body of `KSecantsAll`, with P and k chosen before the space, the diagram and b. -/
theorem uniform_secants (hm : UniformModulus.{v}) (hg : UniformGap.{v}) :
    ∃ P k : ℝ, 1 ≤ P ∧ 0 < k ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∀ b ∈ Ioc (0 : ℝ) 1,
        ∃ u β : ℕ → ℝ, ∀ j : ℕ,
          let x := u (j + 1)
          let y := β j
          let z := u j
          let K := fun s : ℝ => X.speed s - X.speed 0
          let left := (K y - K x) / (y - x)
          let right := (K z - K y) / (z - y)
          0 < x ∧ x < y ∧ y < z ∧ z ≤ b / 2 ∧
            k * b ^ P * (2 : ℝ) ^ (-(P * j)) ≤ min (y - x) (z - y) * (right - left) := by
  obtain ⟨a,γ,M,ha,hγ,hM,hm⟩ := hm
  obtain ⟨cap,ξ,q,c,C,hcap,-,-,-,hc,-,hg⟩ := hg
  let h := min (min a cap) (1/2)
  have h0 : 0 < h := lt_min (lt_min ha hcap) (by norm_num)
  obtain ⟨P,k,hP,hk,he⟩ := secant_constant (A := c*h^(q-1))
    (mul_pos hc (Real.rpow_pos_of_pos h0 _)) hM hγ q
  exact ⟨P,k,hP,hk,fun S _ X b hb => scale_secants X hγ hM hcap hc (hm S X) (hg S X) h0
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) hb (he b hb)⟩

end TetrominoDeposition.Mix
