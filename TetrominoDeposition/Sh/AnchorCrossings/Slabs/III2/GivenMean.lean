/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofGivenMean.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.ExtremeMean
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.OptimalMoment
public import TetrominoDeposition.Shells.Costs.GivenMean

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

open Shells.Costs

theorem given_mean (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hv : III2.Speed.{u} v) (hS : S.Physical v)
    (hF : III2.FixedTails.{u} (v 0) S.B) (hM : III2.MeanLimit.{u} S v)
    {Q ξ : ℝ} (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ θ A r₀ : ℝ, 0 < θ ∧ 0 < A ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (r : Time) (q : ℝ), r₀ ≤ r → |q| ≤ Q*S.u r →
          ∃ (l : ℝ) (D C : Bool → Ω → ℝ), 0 ≤ l ∧ l ≤ 1 ∧
            (∀ i, AEMeasurable (D i) P ∧ AEMeasurable (C i) P ∧
              Integrable (D i) P ∧ Integrable (C i) P ∧
              Integrable (fun ω => Real.exp (θ*(|D i ω|/S.W r+|C i ω|/S.B r))) P ∧
              ∫ ω, Real.exp (θ*(|D i ω|/S.W r+|C i ω|/S.B r)) ∂P ≤ A ∧
              ∀ᵐ w ∂P.prod P, ∃ p : History,
                FromZero (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) p ∧
                (p.displacement:ℝ) = D i w.2 ∧ III2.cost (v 0) p = C i w.2) ∧
            l*(∫ ω, D true ω ∂P)+(1-l)*(∫ ω, D false ω ∂P) = m*r*q ∧
            ∀ U ∈ upperBounds (Dual.values v q),
              l*(∫ ω, C true ω ∂P)+(1-l)*(∫ ω, C false ω ∂P) ≤ m*r*U+ξ*m*S.B r := by
  have hst : Dual.Standing S v := ⟨hS,hv.1,hv.2.1⟩
  obtain ⟨P₀,r₁,hP₁,hr₁,hg⟩ := gain_growth hst (Q := Q+1) (by linarith)
  have hP₀ : 0 < P₀ := by linarith
  let ε := min ξ (1/4)
  have hε : 0 < ε := lt_min hξ (by norm_num)
  have hε₁ : ε ≤ 1/4 := min_le_right _ _
  obtain ⟨m₀,_,hm₀⟩ := hM P₀ ε hε
  refine ⟨max m₀ 1,le_max_right _ _,fun m hm => ?_⟩
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  have hmp : (0:ℝ) < m := by exact_mod_cast hm₁
  obtain ⟨r₂,_,hlim⟩ := hm₀ m ((le_max_left _ _).trans hm)
  obtain ⟨θ,A,r₃,hθ,hA,hr₃,hmom⟩ := optimal_moment.{u} paths hS hF hP₀.le hm₁
  obtain ⟨r₄,hr₄,hext⟩ := extreme_mean.{u} paths hS hF hP₀.le
  obtain ⟨L,r₅,hL,hr₅,hlip⟩ := mean_bounds.{u} paths hS hF hP₀.le
  let r₀ := max r₁ (max r₂ (max r₃ (max r₄ r₅)))
  refine ⟨θ/(2*P₀+3),A,r₀,by positivity,hA,hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hk r q hr hq
  have b₁ : r₁ ≤ r := (le_max_left _ _).trans hr
  have t₁ : max r₂ (max r₃ (max r₄ r₅)) ≤ r := (le_max_right _ _).trans hr
  have b₂ : r₂ ≤ r := (le_max_left _ _).trans t₁
  have t₂ : max r₃ (max r₄ r₅) ≤ r := (le_max_right _ _).trans t₁
  have b₃ : r₃ ≤ r := (le_max_left _ _).trans t₂
  have t₃ : max r₄ r₅ ≤ r := (le_max_right _ _).trans t₂
  have b₄ : r₄ ≤ r := (le_max_left _ _).trans t₃
  have b₅ : r₅ ≤ r := (le_max_right _ _).trans t₃
  have hr₀ : (0:ℝ) < r := hst.t₀_pos.trans_le (hr₁.trans b₁)
  have hB := hS.pos r hr₀
  have hW : 0 < S.W r := pow_pos hB 2
  have hu := hst.u_pos hr₀
  have hT : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  let x := q/S.u r
  have hx : |x| ≤ Q := by
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]; exact hq
  have hxq : x*(m*S.W r) = m*r*q := by
    rw [Dual.Standing.W_eq_mul hr₀]
    change q/S.u r*(m*(r*S.u r)) = _
    field_simp
  let a := meanAt P N M S v m r
  have ha : ∀ p, |p| ≤ P₀ → |a p-gainAt S v r p| ≤ ε := fun p hp => hlim Ω P N hk.1 r p b₂ hp
  let g : ℝ → ℝ := fun p => a p-p*x
  have g₀ : g 0 ≤ ε := by
    have h₁ := (abs_le.mp (ha 0 (by simpa using hP₀.le))).2
    have h₂ : gainAt S v r 0 = 0 := by simp [gainAt,kappa]
    change a 0-0*x ≤ ε
    linarith
  obtain ⟨g₁,g₂⟩ := hg r b₁
  have hx₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hP₀.le
  have hx₂ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hP₀.le
  have hcont : ContinuousOn g (Icc (-P₀) P₀) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨min 1 (e/(L+1)),by positivity,fun {p'} hp' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have d₁ : |p'-p| ≤ 1 := hd.le.trans (min_le_left _ _)
    have d₂ : |p'-p| * (L+1) < e := (lt_div_iff₀ (by linarith)).mp (hd.trans_le (min_le_right _ _))
    have l₁ := (hlip Ω P N M hk m r p hm₁ b₅ (abs_le.mpr hp)).2.2 (p'-p) d₁
    have l₂ := (hlip Ω P N M hk m r p' hm₁ b₅ (abs_le.mpr hp')).2.2 (p-p')
      (by rwa [abs_sub_comm])
    rw [add_sub_cancel] at l₁ l₂
    rw [abs_sub_comm p p'] at l₂
    have := abs_nonneg (p'-p)
    change |a p'-a p| < e
    rw [abs_lt]
    constructor <;> nlinarith
  have end₁ : g 0 < g P₀ := by
    have h₁ := (abs_le.mp (ha P₀ (abs_of_pos hP₀).le)).1
    change _ < a P₀-P₀*x
    nlinarith
  have end₂ : g 0 < g (-P₀) := by
    have h₁ := (abs_le.mp (ha (-P₀) (by rw [abs_neg,abs_of_pos hP₀]))).1
    change _ < a (-P₀)-(-P₀)*x
    nlinarith
  obtain ⟨p,hp,hmin⟩ := interior_min hP₀ hcont end₁ end₂
  have near : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), a p+s*(σ*x) ≤ a (p+s*σ) := by
    intro σ hσ
    have hσ₁ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hp)] with s hs
    have h₁ : |p+s*σ| ≤ P₀ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,hσ₁,mul_one,abs_of_pos hs.1]
      linarith [hs.2]
    have h₂ : a p-p*x ≤ a (p+s*σ)-(p+s*σ)*x := hmin _ h₁
    linarith
  obtain ⟨D₁,m₁,i₁,w₁,s₁⟩ := hext Ω P N M hk m r p 1 hm₁ b₄ hp.le (.inl rfl)
  obtain ⟨D₂,m₂,i₂,w₂,s₂⟩ := hext Ω P N M hk m r p (-1) hm₁ b₄ hp.le (.inr rfl)
  have e₁ := s₁ _ (near 1 (.inl rfl))
  have e₂ := s₂ _ (near (-1) (.inr rfl))
  rw [one_mul,one_mul,hxq] at e₁
  have e₂' : ∫ ω, D₂ ω ∂P ≤ m*r*q := by
    have : -1*x*(m*S.W r) = -(m*r*q) := by rw [← hxq]; ring
    rw [this] at e₂
    linarith
  obtain ⟨l,l₀,l₁,hl⟩ := mixture e₂' e₁
  obtain ⟨mY,iY,bY,oY⟩ := hmom Ω P N M hk r p b₃ hp.le
  set Y := reach N M S v r p (m*r)
  let G : Ω → ℝ := panelExcess N M v (p/S.B r) (m*r)
  have iG : Integrable G P := (hlip Ω P N M hk m r p hm₁ b₅ hp.le).1
  have main : ∀ D : Ω → ℝ, AEMeasurable D P → Integrable D P →
      (∀ᵐ w ∂P.prod P, ∃ o : History,
        Optimizer v (p/S.B r) (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) o ∧
          (o.displacement:ℝ) = D w.2) →
      let C := fun ω => p/S.B r*D ω-G ω
      AEMeasurable D P ∧ AEMeasurable C P ∧ Integrable D P ∧ Integrable C P ∧
        Integrable (fun ω => Real.exp (θ/(2*P₀+3)*(|D ω|/S.W r+|C ω|/S.B r))) P ∧
        ∫ ω, Real.exp (θ/(2*P₀+3)*(|D ω|/S.W r+|C ω|/S.B r)) ∂P ≤ A ∧
        ∀ᵐ w ∂P.prod P, ∃ o : History,
          FromZero (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) o ∧
          (o.displacement:ℝ) = D w.2 ∧ III2.cost (v 0) o = C w.2 := by
    intro D mD iD hD C
    have iC : Integrable C P := (iD.const_mul _).sub iG
    have both : ∀ᵐ w ∂P.prod P, (∃ o : History,
        FromZero (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) o ∧
        (o.displacement:ℝ) = D w.2 ∧ III2.cost (v 0) o = C w.2) ∧
        |D w.2|/S.W r+|C w.2|/S.B r ≤ (2*P₀+3)*Y w.2 := by
      filter_upwards [hD,oY,excess_greatest paths hk v] with w ⟨o,ho,hd⟩ hb hw
      have hw := hw (m*r) (p/S.B r)
      rw [hT] at hw
      have hc : p/S.B r*o.displacement-III2.cost (v 0) o = G w.2 := by
        refine le_antisymm (hw.2 ⟨o,ho.1,rfl⟩) ?_
        obtain ⟨o',h₁,h₂⟩ := hw.1
        exact h₂.symm.trans_le (ho.2 o' h₁)
      have hc' : III2.cost (v 0) o = C w.2 := by
        change _ = p/S.B r*D w.2-G w.2
        rw [← hd,← hc]
        ring
      obtain ⟨h₁,h₂⟩ := hb o ho
      rw [hd] at h₁
      rw [hc'] at h₂
      exact ⟨⟨o,ho.1,hd,hc'⟩,by linarith⟩
    have bd : ∀ᵐ ω ∂P, |D ω|/S.W r+|C ω|/S.B r ≤ (2*P₀+3)*Y ω := by
      have h₁ := Measure.ae_ae_of_ae_prod (both.mono fun _ h => h.2)
      obtain ⟨_,h₂⟩ := h₁.exists
      exact h₂
    have le : ∀ᵐ ω ∂P, Real.exp (θ/(2*P₀+3)*(|D ω|/S.W r+|C ω|/S.B r)) ≤ Real.exp (θ*Y ω) := by
      filter_upwards [bd] with ω h
      refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
      field_simp
    have mE : AEStronglyMeasurable
        (fun ω => Real.exp (θ/(2*P₀+3)*(|D ω|/S.W r+|C ω|/S.B r))) P := by
      have c₁ := continuous_abs.measurable.comp_aemeasurable mD
      have c₂ := continuous_abs.measurable.comp_aemeasurable iC.aemeasurable
      exact (Real.measurable_exp.comp_aemeasurable
        (((c₁.div_const _).add (c₂.div_const _)).const_mul _)).aestronglyMeasurable
    have iE : Integrable (fun ω => Real.exp (θ/(2*P₀+3)*(|D ω|/S.W r+|C ω|/S.B r))) P :=
      iY.mono' mE (le.mono fun ω h => by rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)])
    exact ⟨mD,iC.aemeasurable,iD,iC,iE,(integral_mono_ae iE iY le).trans bY,both.mono fun _ h => h.1⟩
  let D : Bool → Ω → ℝ := fun i => if i then D₁ else D₂
  let C : Bool → Ω → ℝ := fun i ω => p/S.B r*D i ω-G ω
  refine ⟨l,D,C,l₀,l₁,fun i => ?_,hl,fun U hU => ?_⟩
  · cases i
    · exact main D₂ m₂ i₂ w₂
    · exact main D₁ m₁ i₁ w₁
  · have c₁ : ∫ ω, C true ω ∂P = p/S.B r*(∫ ω, D₁ ω ∂P)-∫ ω, G ω ∂P := by
      rw [← integral_const_mul,← integral_sub (i₁.const_mul _) iG]; rfl
    have c₂ : ∫ ω, C false ω ∂P = p/S.B r*(∫ ω, D₂ ω ∂P)-∫ ω, G ω ∂P := by
      rw [← integral_const_mul,← integral_sub (i₂.const_mul _) iG]; rfl
    have hG : ∫ ω, G ω ∂P = m*S.B r*a p := by
      change _ = m*S.B r*((∫ ω, G ω ∂P)/(m*S.B r))
      field_simp
    have hsum : l*(∫ ω, C true ω ∂P)+(1-l)*(∫ ω, C false ω ∂P) =
        p/S.B r*(m*r*q)-m*S.B r*a p := by
      rw [c₁,c₂,← hl,hG]
      ring
    have h₁ : p/S.B r*q-kappa v (p/S.B r) ≤ U := hU ⟨p/S.B r,rfl⟩
    have h₂ := (abs_le.mp (ha p hp.le)).1
    have h₃ : m*S.B r*gainAt S v r p = m*r*kappa v (p/S.B r) := by
      unfold gainAt
      field_simp
    have h₄ : ε ≤ ξ := min_le_left _ _
    have hmB : 0 < m*S.B r := by positivity
    have hmr : 0 < m*(r:ℝ) := by positivity
    have h₅ := mul_le_mul_of_nonneg_left (show gainAt S v r p-ξ ≤ a p by linarith) hmB.le
    have h₆ := mul_le_mul_of_nonneg_left h₁ hmr.le
    rw [hsum]
    rw [mul_sub,h₃] at h₅
    rw [mul_sub] at h₆
    linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
