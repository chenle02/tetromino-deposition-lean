/-
Le Chen. The mean of the tilted maximum in its own units is bounded and Lipschitz in the
tilt, and the maximum is close to its mean. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Variance
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time good)
open Variables (Scales)

universe u

/-- a_{m,r}(p), the mean of F_{mr}(p/b(r)) in units m b(r). -/
def meanAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (M : Ω → Cell.Bits)
    (S : Scales) (v : ℝ → ℝ) (m : ℕ) (r : Time) (p : ℝ) : ℝ :=
  (∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P)/(m*S.B r)

/-- The maximum is convex in the tilt. -/
lemma excess_convex {Ω : Type*} {N : Ω → Counts} {M : Ω → Cell.Bits} {ω : Ω} (hω : good (N ω))
    (v : ℝ → ℝ) (t : Time) {s h k : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    excess N M v ((1-s)*h+s*k) t ω ≤ (1-s)*excess N M v h t ω+s*excess N M v k t ω := by
  let u := Cell.storeField (Cell.fieldOf (N ω) (M ω))
  have hg := fun h => score_greatest hω (M ω) u t h
  obtain ⟨q,hq,he⟩ := (hg ((1-s)*h+s*k)).1
  change ((1-s)*h+s*k)*q.displacement+q.reward = _ at he
  have h₁ := mul_le_mul_of_nonneg_left ((hg h).2 ⟨q,hq,rfl⟩) (by linarith : 0 ≤ 1-s)
  have h₂ := mul_le_mul_of_nonneg_left ((hg k).2 ⟨q,hq,rfl⟩) hs
  change Cell.lineScore _ _ _ _ _ _-_ ≤ (1-s)*(Cell.lineScore _ _ _ _ _ _-_)+
    s*(Cell.lineScore _ _ _ _ _ _-_)
  have h₁ : (1-s)*(h*q.displacement+q.reward) ≤ _ := h₁
  have h₂ : s*(k*q.displacement+q.reward) ≤ _ := h₂
  simp only [comp_apply]
  rw [← he]
  linarith

lemma memLp_of_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (h₁ : AEMeasurable F P) (h₂ : Integrable (fun ω => F ω^4) P) : Integrable F P := by
  refine ((integrable_const 1).add h₂).mono' h₁.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  change |F ω| ≤ 1+F ω^4
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (F ω^2-1),sq_nonneg (F ω-1),sq_nonneg (F ω+1)]

/-- Uniform bounds of the mean at all m ≥ 1 and large r. -/
theorem mean_bounds {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (m : ℕ) (r : Time) (p : ℝ), 1 ≤ m → r₀ ≤ r → |p| ≤ P₀ →
          Integrable (excess N M v (p/S.B r) (m*r)) P ∧ |meanAt P N M S v m r p| ≤ C ∧
          ∀ s : ℝ, |s| ≤ 1 → meanAt P N M S v m r (p+s) ≤ meanAt P N M S v m r p+C*|s| := by
  obtain ⟨C,r₀,hC,hr₀,h⟩ := excess_fourth.{u} hα hS hF (P₀ := P₀+1) (by linarith)
  refine ⟨2*(1+C),r₀,by positivity,hr₀,?_⟩
  intro Ω _ P _ N M hm m r p hm₁ hr hp
  have hr' : (0:ℝ) < r := hS.t₀_pos.trans_le (hr₀.trans hr)
  have hB := hS.pos r hr'
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm₁
  have ht : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  have hD : 0 < m*S.B r := by positivity
  have hall : ∀ q : ℝ, |q| ≤ P₀+1 → Integrable (excess N M v (q/S.B r) (m*r)) P ∧
      |meanAt P N M S v m r q| ≤ 1+C := fun q hq => by
    obtain ⟨h₁,h₂,h₃⟩ := h Ω P N M hm m r q (m*r) hr (by exact_mod_cast hm₁) hq ht
    have hi := memLp_of_fourth h₁ h₂
    refine ⟨hi,?_⟩
    rw [meanAt,abs_div,abs_of_pos hD,div_le_iff₀ hD]
    refine (abs_integral_le_integral_abs).trans ?_
    set D := m*S.B r
    have h₄ : ∀ ω, |excess N M v (q/S.B r) (m*r) ω| ≤
        D+(excess N M v (q/S.B r) (m*r) ω)^4/D^3 := fun ω => by
      set x := excess N M v (q/S.B r) (m*r) ω
      have h₅ : |x/D| ≤ 1+(x/D)^4 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((x/D)^2-1),sq_nonneg (x/D-1),sq_nonneg (x/D+1)]
      rw [abs_div,abs_of_pos hD,div_le_iff₀ hD] at h₅
      refine h₅.trans_eq ?_
      field_simp
    have h₆ : Integrable (fun ω => D+(excess N M v (q/S.B r) (m*r) ω)^4/D^3) P :=
      (integrable_const _).add (h₂.div_const _)
    refine (integral_mono hi.abs h₆ h₄).trans ?_
    rw [integral_add (integrable_const _) (h₂.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have h₅ : (∫ ω, (excess N M v (q/S.B r) (m*r) ω)^4 ∂P)/D^3 ≤ C*D := by
      rw [div_le_iff₀ (by positivity)]
      refine h₃.trans_eq ?_
      ring
    linarith
  have hp' : |p| ≤ P₀+1 := by linarith
  refine ⟨(hall p hp').1,(hall p hp').2.trans (by linarith),fun s hs => ?_⟩
  have key : ∀ e : ℝ, |e| ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      meanAt P N M S v m r (p+s*e) ≤ meanAt P N M S v m r p+2*(1+C)*s := by
    intro e he s hs₀ hs₁
    have hq : |p+e| ≤ P₀+1 := (abs_add_le _ _).trans (add_le_add hp he)
    have hq' : |p+s*e| ≤ P₀+1 := by
      refine (abs_add_le _ _).trans (add_le_add hp ?_)
      rw [abs_mul,abs_of_nonneg hs₀]
      nlinarith [abs_nonneg e]
    have h₁ : ∫ ω, excess N M v ((p+s*e)/S.B r) (m*r) ω ∂P ≤
        (1-s)*(∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P)+
          s*∫ ω, excess N M v ((p+e)/S.B r) (m*r) ω ∂P := by
      rw [← integral_const_mul,← integral_const_mul,
        ← integral_add ((hall p hp').1.const_mul _) ((hall _ hq).1.const_mul _)]
      refine integral_mono_ae (hall _ hq').1
        (((hall p hp').1.const_mul _).add ((hall _ hq).1.const_mul _)) ?_
      filter_upwards [Cell.search_event hm.1] with ω hω
      have := excess_convex (M := M) hω.1 v (m*r) hs₀ hs₁ (h := p/S.B r) (k := (p+e)/S.B r)
      rwa [show (1-s)*(p/S.B r)+s*((p+e)/S.B r) = (p+s*e)/S.B r by ring] at this
    have h₂ : meanAt P N M S v m r (p+s*e) ≤
        (1-s)*meanAt P N M S v m r p+s*meanAt P N M S v m r (p+e) := by
      unfold meanAt
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right h₁ hD.le
    have h₃ := (abs_le.mp (hall p hp').2).1
    have h₄ := (abs_le.mp (hall _ hq).2).2
    nlinarith
  rcases le_total 0 s with hn | hn
  · have := key 1 (by norm_num) s hn (by rwa [abs_of_nonneg hn] at hs)
    rw [mul_one] at this
    rwa [abs_of_nonneg hn]
  · have := key (-1) (by norm_num) (-s) (by linarith) (by rwa [abs_of_nonpos hn] at hs)
    rw [show -s*-1 = s by ring] at this
    rwa [abs_of_nonpos hn]

/-- Chebyshev at the scale m b(r). -/
theorem mean_close (joins : Ring.Joins.{u}) {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales}
    {v : ℝ → ℝ} (hv : Cell.CommonVelocityOn.{u} α v) (hS : S.Physical v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) (hd : Ring.Join.Directions.{u} α (v 0) S.B) (P₀ : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∃ r₁ : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (r : Time) (p e : ℝ), r₁ ≤ (r:ℝ) → |p| ≤ P₀ → 0 < e →
          P.real {ω | m*S.B r*(meanAt P N M S v m r p+e) < excess N M v (p/S.B r) (m*r) ω} ≤
            C*(m:ℝ)^(-δ)/e^2 := by
  obtain ⟨C,δ,hC,hδ,h⟩ := variance_bound.{u} joins hα hv hS hF hd P₀
  refine ⟨C,δ,hC,hδ,fun m hm => ?_⟩
  obtain ⟨r₁,h⟩ := h m hm
  refine ⟨max r₁ S.t₀,fun Ω _ P _ N M hk r p e hr hp he => ?_⟩
  obtain ⟨h₁,h₂⟩ := h Ω P N M hk r p ((le_max_left _ _).trans hr) hp
  have hB := hS.pos r (hS.t₀_pos.trans_le ((le_max_right _ _).trans hr))
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hD : 0 < m*S.B r*e := by positivity
  have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq h₁ hD)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))] at h₃
  refine (measureReal_mono fun ω hω => ?_).trans (h₃.trans ?_)
  · have h₄ : m*S.B r*meanAt P N M S v m r p = ∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P := by
      unfold meanAt
      field_simp
    change _ < _ at hω
    rw [mul_add,h₄] at hω
    have h₅ : m*S.B r*e ≤ excess N M v (p/S.B r) (m*r) ω-∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P := by
      linarith
    exact h₅.trans (le_abs_self _)
  · rw [div_le_iff₀ (by positivity)]
    refine h₂.trans_eq ?_
    rw [show (2:ℝ)-δ = -δ+2 by ring,Real.rpow_add hm₀,Real.rpow_two]
    field_simp

end TetrominoDeposition.Shells.Tilted
