/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofPathTail.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Optimizer
public import TetrominoDeposition.Shells.Tilted.PathTail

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

/-- The two bounds for all tilts and all paths which attain the maximum. -/
def PathGood (S : Scales) (v : ℝ → ℝ) (P₀ L T : ℝ) (X : Cell.AxisZ) (r : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℝ, |p| ≤ P₀ → ∀ q : History, Optimizer v (p/S.B r) (m*r) X q →
    ∑ k ∈ Finset.range m, |pieceMove q (-(m*r)) r k| ≤ L ∧ III2.cost (v 0) q ≤ T

theorem path_tail (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (m : ℕ) (r y : ℝ), 1 ≤ m → r₀ ≤ r → 1 ≤ y →
          (P.prod P).real {w | ¬ PathGood S v P₀ (C*m*y*S.W r) (C*m*y*S.B r)
            (Prod.map (Cell.stored N M) (Cell.stored N M) w) r m} ≤ C*Real.exp (-(c*y)) := by
  obtain ⟨C₁,r₁,hC₁,hr₁,hu⟩ := free_upper_blocks.{u} paths hS hF le_rfl hP
  obtain ⟨C₂,c₂,r₂,hC₂,hc₂,-,hl⟩ := compact_lower.{u} paths hS hF hP
  obtain ⟨C₃,c₃,r₃,hC₃,hc₃,-,ho⟩ := optimizer_tail.{u} paths hS hF hP
  let C := 1+2*C₁+C₂+C₃
  let c := min 1 (min c₂ c₃)
  refine ⟨C,c,max r₁ (max r₂ r₃),by simp only [C]; linarith,
    lt_min one_pos (lt_min hc₂ hc₃),hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm m r y hm₁ hr hy
  have hr₀ : 0 < r := hS.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hB := hS.pos r hr₀
  have hW := hS.W_pos hr₀
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₁
  let t : Time := ⟨m*r,by positivity⟩
  have h₁ := hu Ω P N M hm m r (-(m*r)) 0 y hm₁ ((le_max_left _ _).trans hr) (by linarith)
  have h₂ := hl Ω P N M hm r m y t (((le_max_left _ _).trans (le_max_right _ _)).trans hr)
    hm' hy rfl
  have h₃ := ho Ω P N M hm m r y (((le_max_right _ _).trans (le_max_right _ _)).trans hr) hm' hy
  set f := Prod.map (Cell.stored N M) (Cell.stored N M)
  set E₁ := {w | ¬ ∀ q : History, Diameter.panel (-(m*r)) (m*r) (f w) q →
    |(q.start:ℝ)-0| ≤ 0*m*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
      p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤ C₁*(m+y) -
        (∑ i ∈ Finset.range m,
          |((Diameter.splicePanel q (-(m*r)) r i).displacement:ℝ)|)/S.W r}
  set E₂ := {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ → -(C₂*m*y*S.B r) ≤ panelExcess N M v (p/S.B r) t ω}
  set E₃ := {w | ¬ ∀ p : ℝ, |p| ≤ P₀ → ∀ q : History,
    Optimizer v (p/S.B r) (m*r) (f w) q →
      |(q.displacement:ℝ)|/S.W r ≤ C₃*m*y ∧ |III2.cost (v 0) q|/S.B r ≤ C₃*m*y}
  have h₄ : (P.prod P).real (univ ×ˢ E₂) = P.real E₂ := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  have hsub : (P.prod P).real {w | ¬ PathGood S v P₀ (C*m*y*S.W r) (C*m*y*S.B r) (f w) r m} ≤
      (P.prod P).real ((E₁ ∪ univ ×ˢ E₂) ∪ E₃) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [excess_greatest paths hm v] with w hw hbad
    by_contra hgood
    obtain ⟨hg,hg₃⟩ := not_or.mp hgood
    obtain ⟨hg₁,hg₂⟩ := not_or.mp hg
    have hg₁ := not_not.mp hg₁
    have hg₃ := not_not.mp hg₃
    have hg₂ : ∀ p : ℝ, |p| ≤ P₀ → -(C₂*m*y*S.B r) ≤ panelExcess N M v (p/S.B r) t w.2 :=
      not_not.mp fun h => hg₂ ⟨mem_univ _,h⟩
    refine hbad fun p hp q hq => ?_
    have hv : panelExcess N M v (p/S.B r) t w.2 = p/S.B r*q.displacement-III2.cost (v 0) q := by
      obtain ⟨q',hq',he⟩ := (hw t (p/S.B r)).1
      exact le_antisymm (he ▸ hq.2 q' hq') ((hw t (p/S.B r)).2 ⟨q,hq.1,rfl⟩)
    have hup := hg₁ q hq.1.1 (by simp [hq.1.2]) p hp
    have hlo := hg₂ p hp
    rw [hv] at hlo
    have hdiv : (p/S.B r*q.displacement-III2.cost (v 0) q)/S.B r =
        p*q.displacement/S.W r-III2.cost (v 0) q/S.B r := by
      change _ = p*q.displacement/S.B r^2-_
      field_simp
    have hlo' : -(C₂*m*y) ≤ p*q.displacement/S.W r-III2.cost (v 0) q/S.B r := by
      rw [← hdiv,le_div_iff₀ hB]
      linarith
    have hmy : (0:ℝ) < m*y := by positivity
    have hKy : (m:ℝ)+y ≤ 2*(m*y) := by nlinarith
    have hKy' := mul_le_mul_of_nonneg_left hKy hC₁.le
    have hC₁' : 0 ≤ C₁*(m*y) := by positivity
    have hC₂' : 0 ≤ C₂*(m*y) := by positivity
    have hC₃' : 0 ≤ C₃*(m*y) := by positivity
    constructor
    · have h₅ : (∑ i ∈ Finset.range m, |pieceMove q (-(m*r)) r i|)/S.W r ≤ C*m*y := by
        change _ ≤ (1+2*C₁+C₂+C₃)*m*y
        simp only [pieceMove]
        linarith
      exact (div_le_iff₀ hW).mp h₅
    · have h₅ := (div_le_iff₀ hB).mp (hg₃ p hp q hq).2
      refine (le_abs_self _).trans (h₅.trans (mul_le_mul_of_nonneg_right ?_ hB.le))
      change _ ≤ (1+2*C₁+C₂+C₃)*m*y
      linarith
  have hy₀ : 0 ≤ y := by linarith
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hc₂' : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃' : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  set Z := Real.exp (-(c*y))
  have hZ : 0 < Z := Real.exp_pos _
  have e₁ : Real.exp (-y) ≤ Z := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left hy₀ hc₁))
  have e₂ : Real.exp (-(c₂*y)) ≤ Z :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc₂' hy₀))
  have e₃ : Real.exp (-(c₃*y)) ≤ Z :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc₃' hy₀))
  refine hsub.trans ((measureReal_union_le _ _).trans
    ((add_le_add_left (measureReal_union_le _ _) _).trans ?_))
  rw [h₄]
  calc _ ≤ C₁*Z+C₂*Z+C₃*Z := add_le_add (add_le_add
        (h₁.trans (mul_le_mul_of_nonneg_left e₁ hC₁.le))
        (h₂.trans (mul_le_mul_of_nonneg_left e₂ hC₂.le)))
        (h₃.trans (mul_le_mul_of_nonneg_left e₃ hC₃.le))
    _ ≤ C*Z := by
      change _ ≤ (1+2*C₁+C₂+C₃)*Z
      nlinarith [mul_pos hC₁ hZ]

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
