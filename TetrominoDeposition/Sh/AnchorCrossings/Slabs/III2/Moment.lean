/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofMoment.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Lower
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.FreeEnd
public import TetrominoDeposition.Shells.Tilted.Moment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

/-- Both tails of the tilted maximum. -/
theorem excess_tail (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (K r p y : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → |p| ≤ P₀ → 1 ≤ y → (t:ℝ) = K*r →
          P.real {ω | C*(K*S.B r)*y < |panelExcess N M v (p/S.B r) t ω|} ≤ C*Real.exp (-(c*y)) := by
  obtain ⟨C₁,r₁,hC₁,hr₁,hu⟩ := free_upper.{u} paths hS hF le_rfl hP
  obtain ⟨C₂,c,r₂,hC₂,hc,-,hl⟩ := compact_lower.{u} paths hS hF hP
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
      p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤ C₁*(K+y) - |(q.displacement:ℝ)|/S.W r}
  set E₂ := {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ panelExcess N M v (p/S.B r) t ω}
  set E := {ω | (2*C₁+C₂)*(K*S.B r)*y < |panelExcess N M v (p/S.B r) t ω|}
  have hprod : ∀ A : Set Ω, (P.prod P).real (univ ×ˢ A) = P.real A := fun A => by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  have hsub : (P.prod P).real (univ ×ˢ E) ≤ (P.prod P).real (E₁ ∪ univ ×ˢ E₂) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [excess_greatest paths hm v] with w hw hbad
    by_contra hgood
    obtain ⟨hg₁,hg₂⟩ := not_or.mp hgood
    have hg₁ := not_not.mp hg₁
    have hg₂ : ∀ p : ℝ, |p| ≤ P₀ → -(C₂*K*y*S.B r) ≤ panelExcess N M v (p/S.B r) t w.2 :=
      not_not.mp fun h => hg₂ ⟨mem_univ _,h⟩
    have hbad' : (2*C₁+C₂)*(K*S.B r)*y < |panelExcess N M v (p/S.B r) t w.2| := hbad.2
    refine absurd hbad' (not_lt.mpr (abs_le.mpr ⟨?_,?_⟩))
    · have h₃ : 0 ≤ C₁*(K*S.B r)*y := by positivity
      linarith [hg₂ p hp]
    obtain ⟨q,hq,he⟩ := (hw t (p/S.B r)).1
    change p/S.B r*q.displacement-III2.cost (v 0) q = _ at he
    have hq' : Diameter.panel (-(K*r)) (K*r) (f w) q := by rw [← ht]; exact hq.1
    have hup := hg₁ q hq' (by simp [hq.2]) p hp
    have hd : 0 ≤ |(q.displacement:ℝ)|/S.W r := div_nonneg (abs_nonneg _) (hS.W_pos hr₀).le
    have hdiv : (p/S.B r*q.displacement-III2.cost (v 0) q)/S.B r =
        p*q.displacement/S.W r-III2.cost (v 0) q/S.B r := by
      change _ = p*q.displacement/S.B r^2-_
      field_simp
    rw [← hdiv,he] at hup
    have h₃ : panelExcess N M v (p/S.B r) t w.2/S.B r ≤ C₁*(K+y) := by linarith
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

theorem excess_fourth (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (K r p : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → |p| ≤ P₀ → (t:ℝ) = K*r →
          AEMeasurable (panelExcess N M v (p/S.B r) t) P ∧
          Integrable (fun ω => panelExcess N M v (p/S.B r) t ω^4) P ∧
          ∫ ω, panelExcess N M v (p/S.B r) t ω^4 ∂P ≤ C*(K*S.B r)^4 := by
  obtain ⟨C,c,r₀,hC,hc,hr₀,h⟩ := excess_tail.{u} paths hS hF hP
  obtain ⟨G,hG,hf⟩ := fourth_tail.{u} hC hc
  refine ⟨G*C^4,r₀,by positivity,hr₀,fun Ω _ P _ N M hm K r p t hr hK hp ht => ?_⟩
  have hB := hS.pos r (hS.t₀_pos.trans_le (hr₀.trans hr))
  have hX : AEMeasurable (panelExcess N M v (p/S.B r) t) P :=
    (field_int hm.1 t (p/S.B r) 0).aemeasurable.sub_const _
  obtain ⟨h₁,h₂⟩ := hf hX (M := C*(K*S.B r)) (by positivity)
    fun y hy => h Ω P N M hm K r p y t hr hK hp hy ht
  exact ⟨hX,h₁,h₂.trans_eq (by ring)⟩

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
