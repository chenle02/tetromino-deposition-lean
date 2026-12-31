/-
Le Chen. The extreme displacements of best paths and their means. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.OptimalMoment
public import TetrominoDeposition.Shells.Tilted.MeanLipschitz
public import TetrominoDeposition.Shells.LineInput.Product

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts Time)
open Variables (Scales)
open Tilted (excess Optimizer meanAt FromZero)

universe u

/-- The maximum of finitely many affine functions is affine just beyond h, with
the slope of a function attaining it at h. -/
lemma finite_slope {ι : Type*} {s : Set ι} (hs : s.Finite) {d c : ι → ℝ} {F : ℝ → ℝ}
    (hF : ∀ h, IsGreatest ((fun i => h*d i-c i) '' s) (F h)) (h : ℝ) :
    ∃ i ∈ s, h*d i-c i = F h ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), F (h+e) = F h+e*d i := by
  have hfin : {i ∈ s | h*d i-c i = F h}.Finite := hs.subset (sep_subset _ _)
  obtain ⟨j,hj,hj'⟩ := (hF h).1
  obtain ⟨i,⟨hi,hi'⟩,hmax⟩ := hfin.exists_maximalFor d _ ⟨j,hj,hj'⟩
  refine ⟨i,hi,hi',?_⟩
  have hall : ∀ k ∈ s, ∀ᶠ e in 𝓝[>] (0:ℝ), (h+e)*d k-c k ≤ F h+e*d i := by
    intro k hk
    have hle : h*d k-c k ≤ F h := (hF h).2 ⟨k,hk,rfl⟩
    rcases hle.eq_or_lt with he | hlt
    · have hd : d k ≤ d i := by
        rcases le_total (d k) (d i) with h₁ | h₁
        · exact h₁
        · exact hmax ⟨hk,he⟩ h₁
      filter_upwards [self_mem_nhdsWithin] with e he₀
      have := mul_le_mul_of_nonneg_left hd (le_of_lt he₀)
      linarith
    · have hc : Tendsto (fun e : ℝ => (h+e)*d k-c k-e*d i) (𝓝[>] 0) (𝓝 (h*d k-c k)) := by
        have : Continuous fun e : ℝ => (h+e)*d k-c k-e*d i := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually_lt_const hlt] with e he
      linarith
  filter_upwards [(hs.eventually_all).mpr hall] with e he
  obtain ⟨k,hk,hk'⟩ := (hF (h+e)).1
  refine le_antisymm (hk' ▸ he k hk) ?_
  have h₁ : (h+e)*d i-c i ≤ F (h+e) := (hF (h+e)).2 ⟨i,hi,rfl⟩
  linarith

/-- The paths of duration t from zero form a finite set. -/
lemma fromZero_finite {X : Cell.AxisZ} (h : FiniteSearch X) (t : ℝ) :
    {q | FromZero t X q}.Finite := h _ _ _ _

/-- For each sign σ there is a best path at tilt p/b(r) whose displacement D is
measurable, and σ E D is at least the slope of the mean score on that side. -/
theorem extreme_mean {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (m : ℕ) (r : Time) (p σ : ℝ), 1 ≤ m → r₀ ≤ r → |p| ≤ P₀ → (σ = 1 ∨ σ = -1) →
          ∃ D : Ω → ℝ, AEMeasurable D P ∧ Integrable D P ∧
            (∀ᵐ w ∂P.prod P, ∃ q : History,
              Optimizer v (p/S.B r) (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧
                (q.displacement:ℝ) = D w.2) ∧
            ∀ x : ℝ, (∀ᶠ s in 𝓝[>] (0:ℝ),
                meanAt P N M S v m r p+s*x ≤ meanAt P N M S v m r (p+s*σ)) →
              x*(m*S.W r) ≤ σ*∫ ω, D ω ∂P := by
  obtain ⟨_,r₀,_,hr₀,hb⟩ := Tilted.mean_bounds.{u} hα hS hF (P₀ := P₀+1) (by linarith)
  refine ⟨r₀,hr₀,?_⟩
  intro Ω _ P _ N M hm m r p σ hm₁ hr hp hσ
  have hr' : (0:ℝ) < r := hS.t₀_pos.trans_le (hr₀.trans hr)
  have hB := hS.pos r hr'
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm₁
  have hT : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  have hσ₁ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ₂ : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let G : ℝ → Ω → ℝ := fun q => excess N M v (q/S.B r) (m*r)
  have hi : ∀ s : ℝ, |s| ≤ 1 → Integrable (G (p+s*σ)) P := fun s hs => by
    refine (hb Ω P N M hm m r _ hm₁ hr ?_).1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,hσ₁,mul_one]
    linarith
  have hi₀ : Integrable (G p) P := by simpa using hi 0 (by simp)
  -- finite maxima on almost every sample
  have key : ∀ᵐ w ∂P.prod P, ∃ q : History,
      Optimizer v (p/S.B r) (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), G (p+s*σ) w.2 = G p w.2+s*(σ*q.displacement/S.B r)) ∧
      ∀ s : ℝ, G p w.2+s*(σ*q.displacement/S.B r) ≤ G (p+s*σ) w.2 := by
    filter_upwards [Tilted.excess_greatest hm v,LineInput.stored_pair hm] with w hw hf
    have hg : ∀ s : ℝ, IsGreatest ((fun q : History => s*(σ*q.displacement/S.B r)-
        (q.cost (v 0)-p/S.B r*q.displacement)) ''
        {q | FromZero (m*r:ℝ) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q})
        (G (p+s*σ) w.2) := by
      intro s
      have h₁ := hw (m*r) ((p+s*σ)/S.B r)
      rw [hT] at h₁
      convert h₁ using 2
      ring
    obtain ⟨q,hq,h₁,h₂⟩ := finite_slope (fromZero_finite hf.2 _) hg 0
    simp only [zero_mul,zero_add,add_zero] at h₁ h₂
    refine ⟨q,⟨hq,fun q' hq' => ?_⟩,h₂,fun s => ?_⟩
    · have h₃ := (hg 0).2 ⟨q',hq',rfl⟩
      simp only [zero_mul,add_zero] at h₃
      linarith
    · have h₃ : s*(σ*q.displacement/S.B r)-(q.cost (v 0)-p/S.B r*q.displacement) ≤ _ :=
        (hg s).2 ⟨q,hq,rfl⟩
      linarith
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have e₀ : ∀ n, 0 < e n := fun n => by positivity
  have e₁ : ∀ n, e n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have et : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall e₀⟩
  let Q : ℕ → Ω → ℝ := fun n ω => (G (p+e n*σ) ω-G p ω)/e n
  have hQ : ∀ n, Integrable (Q n) P := fun n =>
    ((hi _ (by rw [abs_of_pos (e₀ n)]; exact e₁ n)).sub hi₀).div_const _
  let L : Ω → ℝ := fun ω => limUnder atTop fun n => Q n ω
  let Y : Ω → ℝ := fun ω => |G (p+1*σ) ω-G p ω|+|G p ω-G (p+(-1)*σ) ω|
  have hY : Integrable Y P :=
    ((hi 1 (by simp)).sub hi₀).abs.add (hi₀.sub (hi (-1) (by simp))).abs
  -- one good second sample for almost every ω
  have good : ∀ᵐ w ∂P.prod P, (∃ q : History,
      Optimizer v (p/S.B r) (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧
        σ*q.displacement/S.B r = L w.2) ∧
      Tendsto (fun n => Q n w.2) atTop (𝓝 (L w.2)) ∧ ∀ n, |Q n w.2| ≤ Y w.2 := by
    filter_upwards [key,(Measure.quasiMeasurePreserving_snd (μ := P)).ae
      ((Cell.search_event hm.1).mono fun _ h => h.1)] with w ⟨q,hq,h₁,h₂⟩ hw
    have ht : Tendsto (fun n => Q n w.2) atTop (𝓝 (σ*q.displacement/S.B r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [et.eventually h₁] with n hn
      change _ = (G (p+e n*σ) w.2-G p w.2)/e n
      rw [hn,add_sub_cancel_left,mul_div_cancel_left₀ _ (e₀ n).ne']
    have hL : L w.2 = σ*q.displacement/S.B r := ht.limUnder_eq
    refine ⟨⟨q,hq,hL.symm⟩,hL ▸ ht,fun n => ?_⟩
    have lo : σ*q.displacement/S.B r ≤ Q n w.2 := by
      change _ ≤ (G (p+e n*σ) w.2-G p w.2)/e n
      rw [le_div_iff₀ (e₀ n)]
      linarith [h₂ (e n)]
    have up : Q n w.2 ≤ G (p+1*σ) w.2-G p w.2 := by
      change (G (p+e n*σ) w.2-G p w.2)/e n ≤ _
      rw [div_le_iff₀ (e₀ n)]
      have := Tilted.excess_convex (N := N) (M := M) hw v (m*r) (e₀ n).le (e₁ n)
        (h := p/S.B r) (k := (p+1*σ)/S.B r)
      rw [show (1-e n)*(p/S.B r)+e n*((p+1*σ)/S.B r) = (p+e n*σ)/S.B r by ring] at this
      change G (p+e n*σ) w.2 ≤ (1-e n)*G p w.2+e n*G (p+1*σ) w.2 at this
      linarith
    have h₃ := h₂ (-1)
    refine abs_le.mpr ⟨?_,?_⟩
    · have := le_abs_self (G p w.2-G (p+(-1)*σ) w.2)
      have h₄ := abs_nonneg (G (p+1*σ) w.2-G p w.2)
      have h₅ := neg_abs_le (G p w.2-G (p+(-1)*σ) w.2)
      change -(|G (p+1*σ) w.2-G p w.2|+|G p w.2-G (p+(-1)*σ) w.2|) ≤ _
      linarith
    · exact up.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have one : ∀ {A : Ω → Prop}, (∀ᵐ w ∂P.prod P, A w.2) → ∀ᵐ ω ∂P, A ω := fun {A} h => by
    have h₁ := Measure.ae_ae_of_ae_prod h
    obtain ⟨_,h₂⟩ := h₁.exists
    exact h₂
  have hlim := one (A := fun ω => Tendsto (fun n => Q n ω) atTop (𝓝 (L ω)))
    (good.mono fun _ h => h.2.1)
  have hbd := one (A := fun ω => ∀ n, |Q n ω| ≤ Y ω) (good.mono fun _ h => h.2.2)
  have mL : AEMeasurable L P := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hQ n).aemeasurable) hlim
  have hc := tendsto_integral_of_dominated_convergence Y
    (fun n => (hQ n).aestronglyMeasurable) hY
    (fun n => hbd.mono fun ω h => (Real.norm_eq_abs _).trans_le (h n)) hlim
  have iL : Integrable L P := by
    refine hY.mono' mL.aestronglyMeasurable ?_
    filter_upwards [hlim,hbd] with ω h₁ h₂
    rw [Real.norm_eq_abs]
    exact le_of_tendsto h₁.abs (Eventually.of_forall h₂)
  refine ⟨fun ω => σ*S.B r*L ω,mL.const_mul _,iL.const_mul _,?_,fun x hx => ?_⟩
  · filter_upwards [good] with w ⟨⟨q,hq,h₁⟩,_⟩
    refine ⟨q,hq,?_⟩
    rw [← h₁]
    field_simp
    linear_combination -(q.displacement:ℝ)*hσ₂
  · have h₀ : σ*(σ*S.B r*∫ ω, L ω ∂P) = S.B r*∫ ω, L ω ∂P := by
      linear_combination (S.B r*∫ ω, L ω ∂P)*hσ₂
    rw [integral_const_mul,h₀]
    have h₁ : x*(m*S.B r) ≤ ∫ ω, L ω ∂P := by
      refine ge_of_tendsto hc ((et.eventually hx).mono fun n h₂ => ?_)
      change _ ≤ ∫ ω, (G (p+e n*σ) ω-G p ω)/e n ∂P
      rw [integral_div,integral_sub (hi _ (by rw [abs_of_pos (e₀ n)]; exact e₁ n)) hi₀,
        le_div_iff₀ (e₀ n)]
      have h₃ : 0 < m*S.B r := by positivity
      unfold meanAt at h₂
      rw [← sub_nonneg] at h₂
      have h₄ := mul_nonneg h₂ h₃.le
      rw [sub_mul,add_mul,div_mul_cancel₀ _ h₃.ne',div_mul_cancel₀ _ h₃.ne'] at h₄
      change _ ≤ (∫ ω, excess N M v ((p+e n*σ)/S.B r) (m*r) ω ∂P)-
        ∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P
      linarith
    calc x*(m*S.W r) = S.B r*(x*(m*S.B r)) := by
          change x*(m*S.B r^2) = _
          ring
      _ ≤ S.B r*∫ ω, L ω ∂P := mul_le_mul_of_nonneg_left h₁ hB.le

end TetrominoDeposition.Shells.Costs
