/-
Le Chen. L:mix-many, many meetings, as in CutMeetingsTarget. Two runs of
the argument, for the meetings and for the separation w₀, and the weight over their events.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMeetingsTarget
public import TetrominoDeposition.Mix.Many.Run
import TetrominoDeposition.Mix.Many.Mass
import TetrominoDeposition.Mix.CutRadii
import TetrominoDeposition.Mix.CutSizes
import TetrominoDeposition.Exchange.OptionsMany
import TetrominoDeposition.Exchange.CutsOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange
open Shells
open Shells.Variables (radius indices)
open Many

universe v

/-- Two runs at one cut give the conclusion there. -/
lemma meetings_of_runs {S : Type*} [MeasurableSpace S] (X : Diagram S) {A : ℝ → ℝ} {hor : ℕ → ℝ}
    {n : ℕ} {l : Ordered.Offers} {ρ ε D₀ ξ₁ ξ₂ w₀ : ℝ} {o : Cut} {ω : S} (hn : 1 ≤ n)
    (hρ : 0 < ρ) (hρ' : ρ < 1/2) (hA : ∀ j ∈ indices (1-ρ/2) (1-ρ/4) n, 0 ≤ A (radius j))
    (hroom : 22 * (n:ℝ) ^ (1-ρ/4) ≤ (n:ℝ) ^ (1-ρ/8)) (ho : o ∈ stickyBulk X hor n ρ)
    (h₁ : FewFail X hor A n l ρ (ε/2) D₀ ξ₁ 1 o ω)
    (h₂ : FewFail X hor A n l ρ (ε/2) D₀ ξ₂ w₀ o ω) :
    CutMeetings X A hor n l ρ ε D₀ ξ₁ (min ξ₁ ξ₂) w₀ o ω := by
  classical
  intro Y hY
  obtain ⟨Y₁,s₁,c₁⟩ := h₁
  obtain ⟨Y₂,s₂,c₂⟩ := h₂
  have ha := X.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine few_union (fun j hj k₁ k₂ => not_not.mpr ?_) c₁ c₂
  by_contra hf
  obtain ⟨-,h3⟩ := Exchange.Moments.index_radius hn1 (by linarith) hj
  have hr : 0 < radius j := by unfold radius; positivity
  have h4 : 8*(radius j/X.α) < o.1 := by
    rw [← mul_div_assoc,div_lt_iff₀ ha]
    have := ho.1
    linarith
  exact (Exchange.Many.fails_one (s := cutSystem X hor n l o ω Y) hY s₁ s₂ (div_pos hr ha)
    (div_nonneg (hA j hj) (Real.sqrt_nonneg _)) h4
    (show 8*(radius j/X.α) < hor n - o.1 by linarith [ho.2.1]) hf).elim k₁ k₂

/-- **L:mix-many**, as. -/
theorem cutMeetingsSupply : CutMeetingsSupply.{v} := by
  intro hs _ hin hcount hrad hrej hweight a b R t₀ hR ρ ζ D₀ ε hρ hρ' hζ hζρ hD₀ hε hε'
  have run := fun w (hw : 0 < w) => one_run hs hin hcount hrad hrej hR hρ hρ' hζ hζρ hD₀
    (half_pos hε) (by linarith : ε/2 < 1) hw
  obtain ⟨ξ,hξ,hξ1,κ₁,K₁,n₁,hκ₁,hK₁,h₁⟩ := run 1 one_pos
  refine ⟨ξ,hξ,hξ1,fun w₀ hw₀ => ?_⟩
  obtain ⟨ξ₂,hξ₂,-,κ₂,K₂,n₂,hκ₂,hK₂,h₂⟩ := run w₀ hw₀
  let κ := min (min κ₁ κ₂) 1
  have hκ : 0 < κ := lt_min (lt_min hκ₁ hκ₂) one_pos
  have e₁ : κ ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : κ ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e₃ : κ ≤ 1 := min_le_right _ _
  obtain ⟨M,hM,hweight⟩ := (hweight a b R t₀ hR 4 (by norm_num)).1 2 (κ/8) (by norm_num)
    (by positivity)
  obtain ⟨n₃,-,hweight⟩ := hweight (1/4) (by norm_num)
  let K := 2 + K₁ + K₂
  have hK : 1 ≤ K := by simp only [K]; linarith
  obtain ⟨n₄,h₄⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (show 0 < κ/4 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (M*K))
  obtain ⟨n₅,h₅⟩ := large_size hρ hρ' one_pos one_pos t₀ t₀
  refine ⟨min ξ ξ₂,κ/8,max (max n₁ n₂) (max n₃ (max n₄ (max n₅ 1))),lt_min hξ hξ₂,min_le_left _ _,
    by positivity,?_,?_⟩
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  intro S _ X hor good hgood A hA n hn hhor g hg l hl
  simp only [max_le_iff] at hn
  obtain ⟨⟨m₁,m₂⟩,m₃,m₄,m₅,m₆⟩ := hn
  have := X.prob
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast m₆
  have hn0 : (0:ℝ) < n := by linarith
  have hsize := h₅ n m₅
  obtain ⟨E₁,mE₁,p₁,g₁⟩ := h₁ S X hor A hA n m₁ hhor g hg l hl
  obtain ⟨E₂,mE₂,p₂,g₂⟩ := h₂ S X hor A hA n m₂ hhor g hg l hl
  have pw {x y : ℝ} (h : x ≤ y) : (n:ℝ)^x ≤ (n:ℝ)^y := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hbig : M*K ≤ (n:ℝ)^(κ/4) := h₄ n m₄
  have pE : X.law (E₁ ∪ E₂) ≤ ENNReal.ofReal (K*(n:ℝ)^(-κ)) := by
    refine (measure_union_le _ _).trans ((add_le_add p₁ p₂).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q₁ := mul_le_mul_of_nonneg_left (pw (neg_le_neg e₁)) hK₁.le
    have q₂ := mul_le_mul_of_nonneg_left (pw (neg_le_neg e₂)) hK₂.le
    have q₃ := pw (neg_le_neg e₃)
    calc _ ≤ (n:ℝ)^(-κ) + K₁*(n:ℝ)^(-κ) + ((n:ℝ)^(-κ) + K₂*(n:ℝ)^(-κ)) := by linarith
      _ = K*(n:ℝ)^(-κ) := by simp only [K]; ring
  refine ⟨E₁ ∪ E₂,mE₁.union mE₂,?_,?_,fun ω hω o ho hP => ?_⟩
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity) pE).trans ?_
    calc K*(n:ℝ)^(-κ) ≤ (n:ℝ)^(κ/4)*(n:ℝ)^(-κ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (n:ℝ)^(κ/4-κ) := by rw [← Real.rpow_add hn0]; rfl
      _ ≤ (n:ℝ)^(-(κ/8)) := pw (by linarith)
  · obtain ⟨ha0,hab,hb,-⟩ := hR
    have hgap : 0 ≤ gapPower a b := le_min ha0.le (by linarith)
    have hg' : g ∈ Icc 0 (gapPower a b / 4) := ⟨hg.1,hg.2.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) hgap)⟩
    have hw := hweight S X hor good hgood n m₃
      (by rw [hhor]; exact (Real.rpow_one (n:ℝ)).symm.trans_le (pw (by linarith)))
      (by rw [hhor]; exact pw (by linarith)) (A n) (hA n hsize.tail) g hg' l hl
    refine (rare_mass X.law _ (mE₁.union mE₂)).trans ((mul_le_mul' hw
      (ENNReal.rpow_le_rpow pE (by norm_num))).trans ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k₁ : (K*(n:ℝ)^(-κ))^(1/2:ℝ) ≤ K*(n:ℝ)^(-κ/2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hn0.le,
        show -κ*(1/2) = -κ/2 by ring]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hK
        (by norm_num)).trans_eq (Real.rpow_one K)) (by positivity)
    calc M*(n:ℝ)^(κ/8)*(K*(n:ℝ)^(-κ))^(1/2:ℝ) ≤ M*(n:ℝ)^(κ/8)*(K*(n:ℝ)^(-κ/2)) :=
          mul_le_mul_of_nonneg_left k₁ (by positivity)
      _ = M*K*((n:ℝ)^(κ/8)*(n:ℝ)^(-κ/2)) := by ring
      _ ≤ (n:ℝ)^(κ/4)*((n:ℝ)^(κ/8)*(n:ℝ)^(-κ/2)) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = (n:ℝ)^(-(κ/8)) := by
          rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
          congr 1
          ring
  · intro Y hY
    have hω₁ := g₁ ω (fun k => hω (.inl k)) hY.good o ho hP
    have hω₂ := g₂ ω (fun k => hω (.inr k)) hY.good o ho hP
    refine meetings_of_runs X m₆ hρ hρ' (fun j hj => ?_) hsize.room ho hω₁ hω₂ Y hY
    exact zero_le_one.trans (hA _ (hsize.ages.trans
      (Exchange.Moments.index_radius hn1 (by linarith) hj).1)).1

end TetrominoDeposition.Mix
