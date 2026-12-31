/-
Le Chen. Exponential moments for all best paths at once. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Moment
public import TetrominoDeposition.Shells.Tilted.Optimizer
public import TetrominoDeposition.Cell.DirectionExp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts Time)
open Variables (Scales)
open Tilted (excess Optimizer)

universe u

/-- The best scores at three neighbouring tilts, in units b(r). -/
def reach {Ω : Type*} (N : Ω → Counts) (M : Ω → Cell.Bits) (S : Scales) (v : ℝ → ℝ)
    (r p : ℝ) (t : Time) (ω : Ω) : ℝ :=
  max |excess N M v (p/S.B r) t ω|
    (max |excess N M v ((p+1)/S.B r) t ω| |excess N M v ((p-1)/S.B r) t ω|) / S.B r

/-- Comparing a best path at p with the maxima at p ± 1 bounds its displacement. -/
lemma optimal_bound {B p P₀ d c E E₁ E₂ Y : ℝ} (hB : 0 < B) (hp : |p| ≤ P₀)
    (h₀ : p/B*d-c = E) (h₁ : (p+1)/B*d-c ≤ E₁) (h₂ : (p-1)/B*d-c ≤ E₂)
    (y₀ : |E| ≤ Y*B) (y₁ : |E₁| ≤ Y*B) (y₂ : |E₂| ≤ Y*B) :
    |d|/B^2 ≤ 2*Y ∧ |c|/B ≤ (2*P₀+1)*Y := by
  have hd : |d/B| ≤ 2*Y*B := by
    have e₁ : (p+1)/B*d = p/B*d+d/B := by ring
    have e₂ : (p-1)/B*d = p/B*d-d/B := by ring
    rw [e₁] at h₁
    rw [e₂] at h₂
    rw [abs_le] at *
    constructor <;> linarith [y₀.1,y₀.2,y₁.2,y₂.2]
  have hd' : |d|/B^2 ≤ 2*Y := by
    rw [abs_div,abs_of_pos hB,div_le_iff₀ hB] at hd
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hd',?_⟩
  have hc : c = p*(d/B)-E := by rw [← h₀]; ring
  rw [div_le_iff₀ hB,hc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul hp hd (abs_nonneg _) ((abs_nonneg p).trans hp)
  linarith

/-- For fixed m the displacement and the cost of every best path of duration m r
from zero are at most a multiple of one variable with a uniform exponential
moment. No best path has to be chosen measurably. -/
theorem optimal_moment {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀)
    {m : ℕ} (hm₁ : 1 ≤ m) :
    ∃ θ A r₀ : ℝ, 0 < θ ∧ 0 < A ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (r : Time) (p : ℝ), r₀ ≤ r → |p| ≤ P₀ →
          let Y := reach N M S v r p (m*r)
          AEMeasurable Y P ∧ Integrable (fun ω => Real.exp (θ*Y ω)) P ∧
          ∫ ω, Real.exp (θ*Y ω) ∂P ≤ A ∧
          ∀ᵐ w ∂P.prod P, ∀ q : History,
            Optimizer v (p/S.B r) (m*r) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q →
              |(q.displacement:ℝ)|/S.W r ≤ 2*Y w.2 ∧
              |q.cost (v 0)|/S.B r ≤ (2*P₀+1)*Y w.2 := by
  obtain ⟨C,c,r₁,hC,hc,hr₁,ht⟩ := Tilted.excess_tail.{u} hα hS hF (P₀ := P₀+1) (by linarith)
  obtain ⟨_,r₂,_,_,hf⟩ := Tilted.excess_fourth.{u} hα hS hF (P₀ := P₀+1) (by linarith)
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm₁
  have hm₂ : (1:ℝ) ≤ m := by exact_mod_cast hm₁
  refine ⟨c/2/(C*m),3*C+Real.exp c+1,max r₁ r₂,by positivity,by positivity,
    hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm r p hr hp Y
  have hr₀ : (0:ℝ) < r := hS.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hB := hS.pos r hr₀
  have hT : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  have q₀ : |p| ≤ P₀+1 := by linarith
  have q₁ : |p+1| ≤ P₀+1 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have q₂ : |p-1| ≤ P₀+1 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have me := fun q (hq : |q| ≤ P₀+1) =>
    (hf Ω P N M hm m r q (m*r) ((le_max_right _ _).trans hr) hm₂ hq hT).1
  have ma := fun q (hq : |q| ≤ P₀+1) => continuous_abs.measurable.comp_aemeasurable (me q hq)
  have mY : AEMeasurable Y P := ((ma _ q₀).sup ((ma _ q₁).sup (ma _ q₂))).div_const _
  have hY : ∀ ω, 0 ≤ Y ω := fun ω =>
    div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hB.le
  have hD : 0 < C*m := by positivity
  have tail : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < Y ω/(C*m)} ≤ 3*C*Real.exp (-(c*z)) := by
    intro z hz
    have hh := fun q (hq : |q| ≤ P₀+1) =>
      ht Ω P N M hm m r q z (m*r) ((le_max_left _ _).trans hr) hm₂ hq hz hT
    have hsub : {ω | z < Y ω/(C*m)} ⊆
        {ω | C*(m*S.B r)*z < |excess N M v (p/S.B r) (m*r) ω|} ∪
        ({ω | C*(m*S.B r)*z < |excess N M v ((p+1)/S.B r) (m*r) ω|} ∪
         {ω | C*(m*S.B r)*z < |excess N M v ((p-1)/S.B r) (m*r) ω|}) := by
      intro ω hω
      change z < _/S.B r/(C*m) at hω
      rw [lt_div_iff₀ hD,lt_div_iff₀ hB] at hω
      have e : z*(C*m)*S.B r = C*(m*S.B r)*z := by ring
      rw [e,lt_max_iff,lt_max_iff] at hω
      exact hω
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have h₃ := measureReal_union_le (μ := P)
      {ω | C*(m*S.B r)*z < |excess N M v ((p+1)/S.B r) (m*r) ω|}
      {ω | C*(m*S.B r)*z < |excess N M v ((p-1)/S.B r) (m*r) ω|}
    linarith [hh _ q₀,hh _ q₁,hh _ q₂]
  obtain ⟨i₁,i₂⟩ := Cell.Direction.exp_moment (by positivity : 0 < 3*C) hc
    (mY.div_const (C*m)) (fun ω => div_nonneg (hY ω) hD.le) tail
  have e : (fun ω => Real.exp (c/2*(Y ω/(C*m)))) = fun ω => Real.exp (c/2/(C*m)*Y ω) := by
    funext ω; congr 1; ring
  rw [e] at i₁ i₂
  refine ⟨mY,i₁,i₂,?_⟩
  filter_upwards [Tilted.excess_greatest hm v] with w hw q hq
  have hq' : Tilted.FromZero ((m*r:Time):ℝ) (Prod.map (Cell.stored N M) (Cell.stored N M) w) q := by
    rw [hT]; exact hq.1
  have h₀ : p/S.B r*q.displacement-q.cost (v 0) = excess N M v (p/S.B r) (m*r) w.2 := by
    refine le_antisymm ((hw (m*r) (p/S.B r)).2 ⟨q,hq',rfl⟩) ?_
    obtain ⟨q',h₁,h₂⟩ := (hw (m*r) (p/S.B r)).1
    rw [← h₂]
    exact hq.2 q' (by rw [← hT]; exact h₁)
  have hYB : Y w.2*S.B r = max |excess N M v (p/S.B r) (m*r) w.2|
      (max |excess N M v ((p+1)/S.B r) (m*r) w.2| |excess N M v ((p-1)/S.B r) (m*r) w.2|) :=
    div_mul_cancel₀ _ hB.ne'
  exact optimal_bound hB hp h₀ ((hw (m*r) ((p+1)/S.B r)).2 ⟨q,hq',rfl⟩)
    ((hw (m*r) ((p-1)/S.B r)).2 ⟨q,hq',rfl⟩) (hYB ▸ le_max_left _ _)
    (hYB ▸ (le_max_left _ _).trans (le_max_right _ _))
    (hYB ▸ (le_max_right _ _).trans (le_max_right _ _))

end TetrominoDeposition.Shells.Costs
