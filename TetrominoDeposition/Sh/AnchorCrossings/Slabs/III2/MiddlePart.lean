/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofMiddlePart.lean
for square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.FilmMean
public import TetrominoDeposition.Shells.Costs.MiddlePart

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

open Cell.Chord Shells.Costs Diameter PassageAgreement

/-- L:tt-bins, the middle part. From one site, over n blocks of duration m r, except with
exponentially small probability the clocks have a path of nearly the prescribed displacement
and nearly the least mean cost. The threshold on r does not depend on n. -/
theorem middle (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hv : III2.Speed.{u} v) (hS : S.Physical v)
    (hF : III2.FixedTails.{u} (v 0) S.B) (hM : III2.MeanLimit.{u} S v)
    {Q ξ : ℝ} (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ (m : ℕ) (c n₀ r₀ : ℝ), 1 ≤ m ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks 1 ρ frames flags →
        ∀ (r : Time) (q U : ℝ) (n : ℕ), r₀ ≤ r → |q| ≤ Q*S.u r →
          U ∈ upperBounds (Dual.values v q) → n₀ ≤ n → 1 ≤ n →
          ρ.real {f | ¬ ∃ (d : ℤ) (c' : ℝ), |(d:ℝ)-n*(m*r)*q| ≤ ξ*(n*m)*S.W r ∧
            c' ≤ n*(m*r)*U+ξ*(n*m)*S.B r ∧ Stacked (v 0) (m*r) n f 0 d c'} ≤
              3*Real.exp (-(c*n)) := by
  obtain ⟨m,θ,A,r₀,hm,hθ,hA,hr₀,h⟩ := film_mean.{u} paths hv hS hF hM hQ
    (by positivity : 0 < ξ/3)
  obtain ⟨c,n₀,hc,hch⟩ := choices hθ hA (by positivity : 0 < ξ/3)
  refine ⟨m,c,n₀,r₀,hm,hc,hr₀,fun ρ _ hρ r q U n hr hq hU hn hn₁ => ?_⟩
  obtain ⟨l,d,C,hl₀,hl₁,hd,h₁,h₂⟩ := h ρ hρ r q hr hq
  have hr' : (0:ℝ) < r := by linarith [hS.t₀_ge]
  have hB := hS.pos r hr'
  have hW : 0 < S.W r := pow_pos hB 2
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have ht : 0 < (m*r:Time) := by
    rw [← NNReal.coe_pos]; push_cast; positivity
  let σ : Fin n → Bool := fun i => decide (i.val < ⌊l*n⌋₊)
  -- the three normalized variables
  have key : ∀ X : Bool → Film → ℝ, (∀ i, AEMeasurable (X i) ρ) →
      (∀ i f, |X i f| ≤ |(d i f:ℝ)|/S.W r+|C i f|/S.B r) → ∀ i, AEMeasurable (X i) ρ ∧
        Integrable (fun f => Real.exp (θ*|X i f|)) ρ ∧ ∫ f, Real.exp (θ*|X i f|) ∂ρ ≤ A := by
    intro X mX hX i
    have hle : ∀ f, Real.exp (θ*|X i f|) ≤
        Real.exp (θ*(|(d i f:ℝ)|/S.W r+|C i f|/S.B r)) := fun f =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hX i f) hθ.le)
    have hint : Integrable (fun f => Real.exp (θ*|X i f|)) ρ := (hd i).2.2.1.mono'
      (Real.measurable_exp.comp_aemeasurable ((continuous_abs.measurable.comp_aemeasurable (mX i)).const_mul θ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun f => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hle f)
    exact ⟨mX i,hint,(integral_mono hint (hd i).2.2.1 hle).trans (hd i).2.2.2.1⟩
  have md : ∀ i, Measurable fun f => (d i f:ℝ) := fun i =>
    (measurable_of_countable _).comp (hd i).1
  let X₁ : Bool → Film → ℝ := fun i f => (d i f:ℝ)/S.W r
  let X₂ : Bool → Film → ℝ := fun i f => -((d i f:ℝ)/S.W r)
  let X₃ : Bool → Film → ℝ := fun i f => C i f/S.B r
  have k₁ := key X₁ (fun i => ((md i).div_const _).aemeasurable) fun i f => by
    simp only [X₁]; rw [abs_div,abs_of_pos hW]; exact le_add_of_nonneg_right (by positivity)
  have k₂ := key X₂ (fun i => ((md i).div_const _).neg.aemeasurable) fun i f => by
    simp only [X₂]; rw [abs_neg,abs_div,abs_of_pos hW]
    exact le_add_of_nonneg_right (by positivity)
  have k₃ := key X₃ (fun i => (hd i).2.1.div_const _) fun i f => by
    simp only [X₃]; rw [abs_div,abs_of_pos hB]; exact le_add_of_nonneg_left (by positivity)
  have p₁ := hch ρ X₁ l n hl₀ hl₁ hn k₁
  have p₂ := hch ρ X₂ l n hl₀ hl₁ hn k₂
  have p₃ := hch ρ X₃ l n hl₀ hl₁ hn k₃
  obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  obtain ⟨Θ,_,ν,_,R,hR,hs⟩ :=
    stack_law hρ ht (fun i => (hd i).1) (fun i => (hd i).2.2.2.2) n' σ
  set N : ℝ := ((n'+1:ℕ):ℝ) with hNN
  have hN : N ≤ N*m := le_mul_of_one_le_right (by positivity) hm₀
  let μ : Measure (Fin (n'+1) → Film) := Measure.pi fun _ => ρ
  let E : (Bool → Film → ℝ) → Set (Fin (n'+1) → Film) := fun X =>
    {ω | ¬ ∑ i, X (σ i) (ω i) ≤ N*(l*(∫ f, X true f ∂ρ)+(1-l)*(∫ f, X false f ∂ρ))+2*N*(ξ/3)}
  let G : Set Film := {f | ∃ (d : ℤ) (c' : ℝ), |(d:ℝ)-N*(m*r)*q| ≤ ξ*(N*m)*S.W r ∧
    c' ≤ N*(m*r)*U+ξ*(N*m)*S.B r ∧ Stacked (v 0) (m*r) (n'+1) f 0 d c'}
  have hgood : ∀ᵐ ω ∂ρ.prod ν, R ω ∉ E X₁ ∪ E X₂ ∪ E X₃ → ω.1 ∈ G := by
    filter_upwards [hs] with ω hω hn
    simp only [mem_union,not_or] at hn
    obtain ⟨⟨g₁,g₂⟩,g₃⟩ := hn
    have g₁ := not_not.mp g₁
    have g₂ := not_not.mp g₂
    have g₃ := not_not.mp g₃
    simp only [X₁,X₂,X₃,integral_neg,integral_div,Finset.sum_neg_distrib,
      ← Finset.sum_div] at g₁ g₂ g₃
    have hx : (0:ℝ) ≤ N := by positivity
    refine ⟨_,_,?_,?_,hω⟩
    · rw [Int.cast_sum]
      have e₁ : N*(l*((∫ f, (d true f:ℝ) ∂ρ)/S.W r)+(1-l)*((∫ f, (d false f:ℝ) ∂ρ)/S.W r)) =
          N*(m*r)*q/S.W r := by
        rw [mul_assoc N,← h₁]; ring
      have e₂ : N*(l*(-((∫ f, (d true f:ℝ) ∂ρ)/S.W r))+
          (1-l)*(-((∫ f, (d false f:ℝ) ∂ρ)/S.W r))) = -(N*(m*r)*q/S.W r) := by
        rw [← e₁]; ring
      rw [e₁] at g₁
      rw [e₂] at g₂
      have b₁ : |(∑ i, (d (σ i) (R ω i):ℝ)-N*(m*r)*q)/S.W r| ≤ ξ*(N*m) := by
        rw [sub_div]
        refine abs_le.mpr ⟨?_,?_⟩ <;> nlinarith
      rwa [abs_div,abs_of_pos hW,div_le_iff₀ hW] at b₁
    · have e₃ : N*(l*((∫ f, C true f ∂ρ)/S.B r)+(1-l)*((∫ f, C false f ∂ρ)/S.B r)) ≤
          N*(m*r*U+ξ/3*m*S.B r)/S.B r := by
        rw [show N*(l*((∫ f, C true f ∂ρ)/S.B r)+(1-l)*((∫ f, C false f ∂ρ)/S.B r)) =
          N*(l*(∫ f, C true f ∂ρ)+(1-l)*(∫ f, C false f ∂ρ))/S.B r by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₂ U hU) hx) hB.le
      have b₂ := (div_le_iff₀ hB).mp (g₃.trans (add_le_add e₃ le_rfl))
      rw [add_mul,div_mul_cancel₀ _ hB.ne'] at b₂
      have b₃ : 2*N*(ξ/3)*S.B r ≤ 2*(N*m)*(ξ/3)*S.B r := by gcongr
      refine b₂.trans ?_
      nlinarith
  have hprod : (ρ.prod ν).real (Gᶜ ×ˢ univ) = ρ.real Gᶜ := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  change ρ.real Gᶜ ≤ _
  calc ρ.real Gᶜ ≤ μ.real (E X₁ ∪ E X₂ ∪ E X₃) := by
        rw [← hprod]
        refine HistoryJoin.pull_bad hR (hgood.mono fun ω hω hb => ?_)
        by_contra hn
        exact hb.1 (hω hn)
    _ ≤ μ.real (E X₁)+μ.real (E X₂)+μ.real (E X₃) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ Real.exp (-(c*N))+Real.exp (-(c*N))+Real.exp (-(c*N)) :=
        add_le_add (add_le_add p₁ p₂) p₃
    _ = _ := by ring

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
