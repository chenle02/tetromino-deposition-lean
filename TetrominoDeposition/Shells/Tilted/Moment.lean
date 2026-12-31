/-
Le Chen. Fourth moments of the tilted maximum over K intervals, uniformly in the tilt.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Optimizer
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time)
open Variables (Scales)

universe u

lemma eighth_exp {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, 0 ≤ s → s^8*Real.exp (-(c*s)) ≤ A := by
  refine ⟨(Nat.factorial 8:ℝ)/c^8,by positivity,fun s hs => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c*s) (by positivity) 8
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- An exponential tail at the scale M gives the fourth moment. -/
lemma fourth_tail {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → ℝ} {M : ℝ}, AEMeasurable X P → 0 < M →
      (∀ y : ℝ, 1 ≤ y → P.real {ω | M*y < |X ω|} ≤ C*Real.exp (-(c*y))) →
      Integrable (fun ω => X ω^4) P ∧ ∫ ω, X ω^4 ∂P ≤ K*M^4 := by
  obtain ⟨A,hA,h⟩ := eighth_exp hc
  let G := max 1 (C*A)
  have hG : 1 ≤ G := le_max_left _ _
  refine ⟨2*G,by positivity,fun {Ω} _ {P} _ {X} {M} hX hM ht => ?_⟩
  have hY : AEMeasurable (fun ω => (X ω/M)^4) P := (hX.div_const M).pow_const 4
  obtain ⟨h₁,h₂⟩ := Cell.Chord.layer_moment (p := 1) (C := G) hY (fun ω => by positivity)
    probReal_univ.le (by positivity) (fun t hGt => by
      have ht₁ : 1 ≤ t := hG.trans hGt.le
      have ht₀ : 0 < t := by linarith
      let s := t^(1/4:ℝ)
      have hs : 1 ≤ s := Real.one_le_rpow ht₁ (by norm_num)
      have hs₀ : 0 < s := by linarith
      have hs₄ : s^4 = t := by
        rw [← Real.rpow_natCast,← Real.rpow_mul ht₀.le]
        norm_num
      have hsub : {ω | t < (X ω/M)^4} ⊆ {ω | M*s < |X ω|} := fun ω hω => by
        by_contra hn
        have h₃ : |X ω| ≤ M*s := not_lt.mp hn
        have h₄ : |X ω/M| ≤ s := by
          rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]
          linarith
        have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₄ 4
        rw [hs₄,Even.pow_abs (by decide)] at h₅
        exact absurd hω (not_lt.mpr h₅)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((ht s hs).trans ?_)
      have e : t^(-2:ℝ) = (s^8)⁻¹ := by
        rw [Real.rpow_neg ht₀.le,Real.rpow_two,← hs₄]
        ring
      rw [e,one_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      calc C*Real.exp (-(c*s))*s^8 = C*(s^8*Real.exp (-(c*s))) := by ring
        _ ≤ C*A := mul_le_mul_of_nonneg_left (h s hs₀.le) hC.le
        _ ≤ G := le_max_right _ _
        _ ≤ G^2 := by nlinarith)
  have e : (fun ω => X ω^4) = fun ω => M^4*(X ω/M)^4 := by
    funext ω
    field_simp
  rw [e]
  refine ⟨h₁.const_mul _,?_⟩
  rw [integral_const_mul]
  calc M^4*∫ ω, (X ω/M)^4 ∂P ≤ M^4*(2*1*G) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

/-- Both tails of the tilted maximum. -/
theorem excess_tail {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (K r p y : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → |p| ≤ P₀ → 1 ≤ y → (t:ℝ) = K*r →
          P.real {ω | C*(K*S.B r)*y < |excess N M v (p/S.B r) t ω|} ≤ C*Real.exp (-(c*y)) := by
  obtain ⟨C₁,r₁,hC₁,hr₁,hu⟩ := free_upper.{u} hα hS hF le_rfl hP
  obtain ⟨C₂,c,r₂,hC₂,hc,-,hl⟩ := compact_lower.{u} hS hF hP
  refine ⟨2*C₁+C₂,min c 1,max r₁ r₂,by positivity,lt_min hc one_pos,
    hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm K r p y t hr hK hp hy ht
  have hr₀ : 0 < r := hS.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hB := hS.pos r hr₀
  have h₁ := hu Ω P N M hm K r (-(K*r)) 0 y hK ((le_max_left _ _).trans hr) (by linarith)
  have h₂ := hl Ω P N M hm r K y t ((le_max_right _ _).trans hr) hK hy ht
  set f := Prod.map (Cell.stored N M) (Cell.stored N M)
  set E₁ := {w | ¬ ∀ q : History, Diameter.panel (-(K*r)) (K*r) (f w) q →
    |(q.start:ℝ)-0| ≤ 0*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
      p*q.displacement/S.W r - q.cost (v 0)/S.B r ≤ C₁*(K+y) - |(q.displacement:ℝ)|/S.W r}
  set E₂ := {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ excess N M v (p/S.B r) t ω}
  set E := {ω | (2*C₁+C₂)*(K*S.B r)*y < |excess N M v (p/S.B r) t ω|}
  have hprod : ∀ A : Set Ω, (P.prod P).real (univ ×ˢ A) = P.real A := fun A => by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  have hsub : (P.prod P).real (univ ×ˢ E) ≤ (P.prod P).real (E₁ ∪ univ ×ˢ E₂) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [excess_greatest hm v] with w hw hbad
    by_contra hgood
    obtain ⟨hg₁,hg₂⟩ := not_or.mp hgood
    have hg₁ := not_not.mp hg₁
    have hg₂ : ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ excess N M v (p/S.B r) t w.2 :=
      not_not.mp fun h => hg₂ ⟨mem_univ _,h⟩
    have hbad' : (2*C₁+C₂)*(K*S.B r)*y < |excess N M v (p/S.B r) t w.2| := hbad.2
    refine absurd hbad' (not_lt.mpr (abs_le.mpr ⟨?_,?_⟩))
    · have h₃ : 0 ≤ C₁*(K*S.B r)*y := by positivity
      linarith [hg₂ p hp]
    obtain ⟨q,hq,he⟩ := (hw t (p/S.B r)).1
    change p/S.B r*q.displacement-q.cost (v 0) = _ at he
    have hq' : Diameter.panel (-(K*r)) (K*r) (f w) q := by rw [← ht]; exact hq.1
    have hup := hg₁ q hq' (by simp [hq.2]) p hp
    have hd : 0 ≤ |(q.displacement:ℝ)|/S.W r := div_nonneg (abs_nonneg _) (hS.W_pos hr₀).le
    have hdiv : (p/S.B r*q.displacement-q.cost (v 0))/S.B r =
        p*q.displacement/S.W r-q.cost (v 0)/S.B r := by
      change _ = p*q.displacement/S.B r^2-_
      field_simp
    rw [← hdiv,he] at hup
    have h₃ : excess N M v (p/S.B r) t w.2/S.B r ≤ C₁*(K+y) := by linarith
    rw [div_le_iff₀ hB] at h₃
    have hKy : K+y ≤ 2*(K*y) := by nlinarith
    calc _ ≤ C₁*(K+y)*S.B r := h₃
      _ ≤ C₁*(2*(K*y))*S.B r := by gcongr
      _ ≤ C₁*(2*(K*y))*S.B r+C₂*(K*y)*S.B r := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  rw [← hprod]
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  rw [hprod]
  refine (add_le_add h₁ h₂).trans ?_
  have h₄ : Real.exp (-y) ≤ Real.exp (-(min c 1*y)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c 1])
  have h₅ : Real.exp (-(c*y)) ≤ Real.exp (-(min c 1*y)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c 1])
  have h₆ := Real.exp_pos (-(min c 1*y))
  nlinarith [mul_le_mul_of_nonneg_left h₄ hC₁.le,mul_le_mul_of_nonneg_left h₅ hC₂.le,
    mul_pos hC₁ h₆]

theorem excess_fourth {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (K r p : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → |p| ≤ P₀ → (t:ℝ) = K*r →
          AEMeasurable (excess N M v (p/S.B r) t) P ∧
          Integrable (fun ω => excess N M v (p/S.B r) t ω^4) P ∧
          ∫ ω, excess N M v (p/S.B r) t ω^4 ∂P ≤ C*(K*S.B r)^4 := by
  obtain ⟨C,c,r₀,hC,hc,hr₀,h⟩ := excess_tail.{u} hα hS hF hP
  obtain ⟨G,hG,hf⟩ := fourth_tail.{u} hC hc
  refine ⟨G*C^4,r₀,by positivity,hr₀,fun Ω _ P _ N M hm K r p t hr hK hp ht => ?_⟩
  have hB := hS.pos r (hS.t₀_pos.trans_le (hr₀.trans hr))
  have hX : AEMeasurable (excess N M v (p/S.B r) t) P :=
    (Cell.lineScore_ae (Cell.cell_inputs hm) _ _ _ _).sub_const _
  obtain ⟨h₁,h₂⟩ := hf hX (M := C*(K*S.B r)) (by positivity)
    fun y hy => h Ω P N M hm K r p y t hr hK hp hy ht
  exact ⟨hX,h₁,h₂.trans_eq (by ring)⟩

end TetrominoDeposition.Shells.Tilted
