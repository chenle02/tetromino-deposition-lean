/-
Le Chen. The displacement and the cost of every optimizer have exponential tails at a
fixed number of intervals. For use in H08. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.FreeEnd
public import TetrominoDeposition.Shells.Tilted.Passage

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time)
open Variables (Scales)

universe u

/-- q attains F_t(h). -/
def Optimizer (v : ℝ → ℝ) (h t : ℝ) (X : Cell.AxisZ) (q : History) : Prop :=
  FromZero t X q ∧ ∀ q', FromZero t X q' →
    h*q'.displacement-q'.cost (v 0) ≤ h*q.displacement-q.cost (v 0)

lemma between {x d c E L U P p : ℝ} (hp : |p| ≤ P) (hx : x = |d|)
    (he : E = p*d-c) (hl : -L ≤ E) (hu : E ≤ U-x) (hL : 0 ≤ L) (hU : 0 ≤ U) :
    x ≤ U+L ∧ |c| ≤ (P+1)*(U+L) := by
  have hP := (abs_nonneg p).trans hp
  have h₁ : x ≤ U+L := by linarith
  have h₀ : 0 ≤ x := hx ▸ abs_nonneg d
  have h₂ : |p*d| ≤ P*(U+L) := by
    rw [abs_mul,← hx]
    exact mul_le_mul hp h₁ h₀ hP
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₂
  refine ⟨h₁,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

/-- Uniformly over |p| ≤ P₀ and all optimizers over the duration K r. This is
a tail bound only; the exponential moments at a fixed K are not derived here. The allowance is K y, not K + y. -/
theorem optimizer_tail {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r y : ℝ, r₀ ≤ r → 1 ≤ K → 1 ≤ y →
          (P.prod P).real {w | ¬ ∀ p : ℝ, |p| ≤ P₀ → ∀ q : History,
            Optimizer v (p/S.B r) (K*r) (f w) q →
              |(q.displacement:ℝ)|/S.W r ≤ C*K*y ∧ |q.cost (v 0)|/S.B r ≤ C*K*y} ≤
            C*Real.exp (-(c*y)) := by
  obtain ⟨C₁,r₁,hC₁,hr₁,hu⟩ := free_upper.{u} hα hS hF le_rfl hP
  obtain ⟨C₂,c,r₂,hC₂,hc,-,hl⟩ := compact_lower.{u} hS hF hP
  let A := 2*C₁+C₂
  have hA : 0 < A := by positivity
  refine ⟨(P₀+1)*A,min c 1,max r₁ r₂,by positivity,lt_min hc one_pos,
    hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm f K r y hr hK hy
  have hr₀ : 0 < r := hS.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hB := hS.pos r hr₀
  let t : Time := ⟨K*r,by positivity⟩
  have h₁ := hu Ω P N M hm K r (-(K*r)) 0 y hK ((le_max_left _ _).trans hr) (by linarith)
  have h₂ := hl Ω P N M hm r K y t ((le_max_right _ _).trans hr) hK hy rfl
  set E₁ := {w | ¬ ∀ q : History, Diameter.panel (-(K*r)) (K*r) (f w) q →
    |(q.start:ℝ)-0| ≤ 0*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
      p*q.displacement/S.W r - q.cost (v 0)/S.B r ≤ C₁*(K+y) - |(q.displacement:ℝ)|/S.W r}
  set E₂ := {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ excess N M v (p/S.B r) t ω}
  have h₃ : (P.prod P).real (univ ×ˢ E₂) = P.real E₂ := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  have hsub : (P.prod P).real {w | ¬ ∀ p : ℝ, |p| ≤ P₀ → ∀ q : History,
      Optimizer v (p/S.B r) (K*r) (f w) q →
        |(q.displacement:ℝ)|/S.W r ≤ (P₀+1)*A*K*y ∧
          |q.cost (v 0)|/S.B r ≤ (P₀+1)*A*K*y} ≤ (P.prod P).real (E₁ ∪ univ ×ˢ E₂) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [excess_greatest hm v] with w hw hbad
    by_contra hgood
    obtain ⟨hg₁,hg₂⟩ := not_or.mp hgood
    have hg₁ := not_not.mp hg₁
    have hg₂ : ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ excess N M v (p/S.B r) t w.2 :=
      not_not.mp fun h => hg₂ ⟨mem_univ _,h⟩
    refine hbad fun p hp q hq => ?_
    have hv : excess N M v (p/S.B r) t w.2 = p/S.B r*q.displacement-q.cost (v 0) := by
      obtain ⟨q',hq',he⟩ := (hw t (p/S.B r)).1
      exact le_antisymm (he ▸ hq.2 q' hq') ((hw t (p/S.B r)).2 ⟨q,hq.1,rfl⟩)
    have hup := hg₁ q hq.1.1 (by simp [hq.1.2]) p hp
    have hlo := hg₂ p hp
    rw [hv] at hlo
    have hdiv : (p/S.B r*q.displacement-q.cost (v 0))/S.B r =
        p*(q.displacement/S.W r)-q.cost (v 0)/S.B r := by
      change _ = p*(q.displacement/S.B r^2)-_
      field_simp
    have hlo' : -(C₂*K*y) ≤ p*(q.displacement/S.W r)-q.cost (v 0)/S.B r := by
      rw [← hdiv,le_div_iff₀ hB]
      linarith
    have hKy : K+y ≤ 2*(K*y) := by nlinarith
    have hup' : p*(q.displacement/S.W r)-q.cost (v 0)/S.B r ≤
        2*C₁*K*y-|(q.displacement:ℝ)|/S.W r := by
      rw [← mul_div_assoc]
      refine hup.trans (sub_le_sub_right ?_ _)
      calc C₁*(K+y) ≤ C₁*(2*(K*y)) := mul_le_mul_of_nonneg_left hKy hC₁.le
        _ = _ := by ring
    obtain ⟨h₄,h₅⟩ := between hp (by rw [abs_div,abs_of_pos (hS.W_pos hr₀)]) rfl hlo' hup'
      (by positivity) (by positivity)
    rw [abs_div,abs_of_pos hB] at h₅
    have e : 2*C₁*K*y+C₂*K*y = A*K*y := by ring
    rw [e] at h₄ h₅
    have h₆ : 0 ≤ P₀*(A*K*y) := by positivity
    exact ⟨by linarith,by linarith⟩
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  rw [h₃]
  have e₁ : Real.exp (-y) ≤ Real.exp (-(min c 1*y)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (by linarith) (min_le_right _ _)))
  have e₂ : Real.exp (-(c*y)) ≤ Real.exp (-(min c 1*y)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
  have e₃ : C₁+C₂ ≤ (P₀+1)*A := by
    have : 0 ≤ P₀*A := by positivity
    linarith
  calc _ ≤ C₁*Real.exp (-y)+C₂*Real.exp (-(c*y)) := add_le_add h₁ h₂
    _ ≤ (C₁+C₂)*Real.exp (-(min c 1*y)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁.le) (mul_le_mul_of_nonneg_left e₂ hC₂.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right e₃ (Real.exp_pos _).le

end TetrominoDeposition.Shells.Tilted
