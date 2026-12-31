/-
Le Chen. The variance step on films. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Exchange
public import TetrominoDeposition.Shells.Tilted.Renewals
public import TetrominoDeposition.Shells.Tilted.PathTail
public import TetrominoDeposition.Shells.Tilted.Split
public import TetrominoDeposition.Shells.HistoryJoin.Closure
public import TetrominoDeposition.Cell.FilmSplit
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ RecordZ)
open Cell.Chord
open Graphical (Counts Time good)
open Variables (Scales)
open Diameter PassageAgreement HistoryJoin TetrominoDeposition.Shells.Dual

universe u

variable {S : Scales} {v : ℝ → ℝ} {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma early_nil (f g : Film) : early 0 f = early 0 g := by
  apply Subtype.ext
  have hz : ∀ (f : Film) i, f.val.1 i 0 = 0 := fun f i => (f.property.1 i).1
  refine Prod.ext ?_ ?_
  · funext i s
    change f.val.1 i (min s 0) = g.val.1 i (min s 0)
    rw [min_eq_right zero_le,hz,hz]
  · funext p
    change (if p.2 < f.val.1 p.1 0 then f.val.2 p else (19,false)) =
      (if p.2 < g.val.1 p.1 0 then g.val.2 p else (19,false))
    rw [hz,hz]
    simp

lemma excess_early {f g : Film} (hf : readyFilm f) (hg : readyFilm g) {t : Time}
    (h : early t f = early t g) (κ : ℝ) :
    excess frames flags v κ t f = excess frames flags v κ t g := by
  have e : t+0+0 = t := by simp
  have h₁ := score_three hf hg e h (early_nil _ _) (early_nil _ _) κ
  have h₂ := score_three hg hf e h.symm (early_nil _ _) (early_nil _ _) κ
  rw [score_film,score_film] at h₁ h₂
  exact congrArg (· - (t:ℝ)*v 0) (le_antisymm h₁ h₂)

/-- The two films of the axis: a third film is read before the origin. -/
def sight (s : Film × Film → Film) (w : (Film × Film) × Film) : ULift.{u} Film × ULift.{u} Film :=
  (ULift.up w.2,ULift.up (s w.1))

lemma sight_mp {s : Film × Film → Film} (hs : MeasurePreserving s (ρ.prod ρ) ρ) :
    MeasurePreserving (sight.{u} s) ((ρ.prod ρ).prod ρ)
      ((ρ.map ULift.up).prod (ρ.map ULift.up)) := by
  have hup : MeasurePreserving (ULift.up.{u} : Film → _) ρ (ρ.map ULift.up) := ⟨measurable_up,rfl⟩
  have : IsProbabilityMeasure (ρ.map (ULift.up.{u} : Film → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  exact (hup.prod hup).comp (Measure.measurePreserving_swap.comp
    (hs.prod (MeasurePreserving.id ρ)))

lemma fourth_diff (a b : ℝ) : (max 0 (a-b)^2)^2 ≤ 8*(a^4+b^4) := by
  have h₁ : max 0 (a-b)^2 ≤ (a-b)^2 := by
    rw [← sq_abs (a-b)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (le_abs_self _)) 2
  have h₂ : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  calc _ ≤ (2*(a^2+b^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (h₁.trans h₂) 2
    _ ≤ _ := by nlinarith [sq_nonneg (a^2-b^2)]

/-- The sum of the squared decreases has a second moment. -/
lemma decrease_moment (hc : MarkedClocks α ρ frames flags) {Z : Film → ℝ}
    (hZ : AEMeasurable Z ρ) (hZ₄ : Integrable (fun f => Z f^4) ρ) (m : ℕ) (r : Time) :
    let F := fun p : Film × Film => ∑ i ∈ Finset.range m,
      max 0 (Z p.1-Z (renew (i*r) r p.1 p.2))^2
    (∀ i < m, Integrable (fun p : Film × Film =>
      max 0 (Z p.1-Z (renew (i*r) r p.1 p.2))^2) (ρ.prod ρ)) ∧
    Integrable F (ρ.prod ρ) ∧ Integrable (fun p => F p^2) (ρ.prod ρ) ∧
      ∫ p, F p^2 ∂(ρ.prod ρ) ≤ 16*(m:ℝ)^2*∫ f, Z f^4 ∂ρ := by
  intro F
  let g : ℕ → Film × Film → ℝ := fun i p => max 0 (Z p.1-Z (renew (i*r) r p.1 p.2))^2
  let k : ℕ → Film × Film → ℝ := fun i p => 8*(Z p.1^4+Z (renew (i*r) r p.1 p.2)^4)
  have hfst : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hg : ∀ i, AEStronglyMeasurable (g i) (ρ.prod ρ) := fun i => by
    have h₁ := hZ.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving
    have h₂ := hZ.comp_quasiMeasurePreserving (renew_mp hc (i*r) r).quasiMeasurePreserving
    exact ((aemeasurable_const.max (h₁.sub h₂)).pow_const 2).aestronglyMeasurable
  have hk₁ : Integrable (fun p : Film × Film => Z p.1^4) (ρ.prod ρ) :=
    hfst.integrable_comp_of_integrable hZ₄
  have hk₂ : ∀ i : ℕ, Integrable (fun p : Film × Film => Z (renew (i*r) r p.1 p.2)^4)
      (ρ.prod ρ) := fun i => (renew_mp hc (i*r) r).integrable_comp_of_integrable hZ₄
  have hk : ∀ i, Integrable (k i) (ρ.prod ρ) := fun i => (hk₁.add (hk₂ i)).const_mul 8
  have hgk : ∀ i p, g i p^2 ≤ k i p := fun i p => fourth_diff _ _
  have hgn : ∀ i p, 0 ≤ g i p := fun i p => sq_nonneg _
  have hgi : ∀ i, Integrable (g i) (ρ.prod ρ) := fun i =>
    ((integrable_const 1).add (hk i)).mono' (hg i) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hgn i p)]
      change g i p ≤ 1+k i p
      nlinarith [hgk i p,sq_nonneg (g i p-1)])
  have hF : Integrable F (ρ.prod ρ) := integrable_finsetSum _ fun i _ => hgi i
  have hFk : ∀ p, F p^2 ≤ m*∑ i ∈ Finset.range m, k i p := fun p => by
    have h₁ := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun i => g i p)
    rw [Finset.card_range] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hgk i p)
      (Nat.cast_nonneg m))
  have hK : Integrable (fun p => (m:ℝ)*∑ i ∈ Finset.range m, k i p) (ρ.prod ρ) :=
    (integrable_finsetSum _ fun i _ => hk i).const_mul _
  have hF₂ : Integrable (fun p => F p^2) (ρ.prod ρ) :=
    hK.mono' (hF.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hFk p)
  refine ⟨fun i _ => hgi i,hF,hF₂,?_⟩
  have pull : ∀ {s : Film × Film → Film}, MeasurePreserving s (ρ.prod ρ) ρ →
      ∫ p, Z (s p)^4 ∂(ρ.prod ρ) = ∫ f, Z f^4 ∂ρ := fun {s} hs => by
    have := integral_map hs.measurable.aemeasurable (f := fun f => Z f^4)
      (by rw [hs.map_eq]; exact hZ₄.aestronglyMeasurable)
    rw [hs.map_eq] at this
    exact this.symm
  have hki : ∀ i, ∫ p, k i p ∂(ρ.prod ρ) = 16*∫ f, Z f^4 ∂ρ := fun i => by
    rw [integral_const_mul,integral_add hk₁ (hk₂ i),pull hfst,pull (renew_mp hc (i*r) r)]
    ring
  refine (integral_mono hF₂ hK hFk).trans (le_of_eq ?_)
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hk i]
  simp only [hki,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end TetrominoDeposition.Shells.Tilted
