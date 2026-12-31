/-
Le Chen. Comparisons on an interval of scales above a given time floor. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Tuning

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

/-- Here U bounds the positions of the offered sources in physical
units. For a free path of duration at least the radius, a larger
reserve G will cover every offer, even before the box is known. -/
structure Regime (D : Setup) (j : ℕ) (X : AxisZ) (σ M U u : ℝ) : Prop where
  act : Active D j X
  tune : Tuning D σ
  margin : Margin D M
  large : D.L ≤ radius j
  floor : D.L ≤ u
  safe : ∀ t, u ≤ t → SlowEnough D t (reserve σ M j t)
  cover : ∀ t, radius j ≤ t → ∃ G, reserve σ M j t ≤ G ∧ U ≤ G^D.N ∧ SlowEnough D t G

namespace Regime
variable (g : Regime D j X σ M U u)
include g

lemma raise (ht : u ≤ t) : Regime D j X σ M U t :=
  ⟨g.act,g.tune,g.margin,g.large,g.floor.trans ht,fun _ h => g.safe _ (ht.trans h),g.cover⟩

lemma pos : 0 < u := zero_lt_one.trans_le (D.unit.trans g.floor)

lemma above (ht : u ≤ t) : M ≤ reserve σ M j t :=
  reserve_lo j g.tune.pos g.margin.pos.le (g.pos.trans_le ht)

lemma ready (ht : u ≤ t) : Ready D j X t (reserve σ M j t) := by
  have hl := g.floor.trans ht
  have ha := g.above ht
  exact ⟨⟨g.act,hl,g.margin.head.trans ha,g.tune.scope j g.margin.one hl⟩,g.safe _ ht,
    g.margin.far.trans ha,g.margin.jump.trans ha⟩

lemma size (ht : u ≤ t) (hk : K ≤ M) :
    K * D.S.W (radius j) ≤ reserve σ M j t^(D.N-2) * D.S.W t := by
  have ht0 := g.pos.trans_le ht
  have hc := stretch_lo j ht0
  have h1 : D.S.W (radius j) ≤ stretch j t * D.S.W t := by
    rcases le_total (radius j) t with h|h
    · exact (D.phys.W_mono (radius_pos _) h).trans
        (le_mul_of_one_le_left (D.phys.W_pos ht0).le hc)
    · exact (D.phys.upperWidth (D.threshold.trans (g.floor.trans ht)) h).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (D.phys.W_pos ht0).le)
  refine (mul_le_mul_of_nonneg_right hk (D.phys.W_pos (radius_pos j)).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h1 g.margin.pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (g.tune.reach j g.margin.one ht0) (D.phys.W_pos ht0).le

lemma sizeN (ht : u ≤ t) (hk : K ≤ M) :
    K * D.S.W (radius j) ≤ reserve σ M j t^D.N * D.S.W t :=
  (g.size ht hk).trans (mul_le_mul_of_nonneg_right
    ((g.ready ht).A_power (Nat.sub_le _ _)) (g.ready ht).hW.le)

lemma span (ht : u ≤ t) (hh : H ≤ M) :
    H*radius j ≤ reserve σ M j t^D.N * t := by
  have ht0 := g.pos.trans_le ht
  have h := (le_max_right (t/radius j) (radius j/t))
  have h1 := (g.tune.reach j g.margin.one ht0).trans ((g.ready ht).A_power (Nat.sub_le _ _))
  apply (mul_le_mul_of_nonneg_right hh (radius_pos j).le).trans
  rw [← div_le_iff₀ ht0, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h g.margin.pos.le).trans h1

lemma anchor (hc : p.Valid X o) (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧
    nearSite (K*D.S.W (radius j)) (p.site d))
    (h : Around p o l r a b) (ht : u ≤ elapsed a b) (hk : K ≤ M) :
    WideVisit D (elapsed a b) (reserve σ M j (elapsed a b)) o (p.restrict a b) := by
  obtain ⟨d,hd,hi,hx⟩ := hv
  have h' := h.on hd hi
  refine ⟨d,h',?_⟩
  rw [cut_site g.act.cut hc h.left h.right h'.2]
  exact le_trans hx (g.size ht hk)

end Regime

end TetrominoDeposition.Shells.Variables
