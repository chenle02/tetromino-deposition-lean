/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. The high-probability
tests for the mesh and its pieces. Adapted from Cell.PhysicalConfinement modules Control and
PieceTest.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofExcess

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.PhysicalScaleRatio Cell.PhysicalExcess
open scoped ENNReal

def Control (n : Counts) (w t : Time) (z v b γ c A : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ),
    Route n Upright.M w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ b^2 →
    (∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w+t) →
      modCutPos n Upright.M w (w+t) cs x y q r e p →
      ((q:ℝ)-(t:ℝ)*v)/b + c * (|(p:ℝ)-y| / b^2) ≤ A) ∧
    (∀ (r₁ r₂ : Time) (e₁ e₂ : Bool) (p₁ p₂ : ℤ),
      r₁ ∈ Icc w (w+t) → r₂ ∈ Icc w (w+t) →
      modBackAge w t r₁ ≤ modBackAge w t r₂ →
      modCutPos n Upright.M w (w+t) cs x y q r₁ e₁ p₁ →
      modCutPos n Upright.M w (w+t) cs x y q r₂ e₂ p₂ →
      ((q:ℝ)-(t:ℝ)*v)/b + c * (|(p₂:ℝ)-p₁| /
        (b^2 * ((modBackAge w t r₂ - modBackAge w t r₁ + 1) / (t:ℝ)) ^ γ)) ≤ A)
lemma control_budget.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) :
    ∃ γ c C T : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ T ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts}, Clocks P N →
      ∀ (A z : ℝ) (w t : Time), 1 ≤ A → T ≤ (t:ℝ) →
        Budget P (C * Real.exp (-(c*A))) fun ω =>
          Control (N ω) w t z (v 0) (B t) γ c A := by
  obtain ⟨γ,c,C,T,_,_,hg,_,hc,hC,hT,_,_,_,hF⟩ := Modulus.estimates data
  refine ⟨γ,c,C,T,hg,hc,hC,hT,?_⟩
  intro Ω _ P _ N hm A z w t hA ht
  obtain ⟨F,_,_,hZ,hu⟩ := hF Ω P N hm
  refine le_trans (real_event_le ?_) (hZ A hA z w t ht)
  filter_upwards [hu z w t ht] with ω hω hbad
  by_contra hn
  have hle := le_of_not_gt hn
  apply hbad
  intro x y q cs hr hy
  obtain ⟨h₁,h₂,_⟩ := hω x y q cs hr hy
  exact ⟨fun _ _ _ hi hp => (h₁ _ _ _ hi hp).trans hle,
    fun _ _ _ _ _ _ hi hj hk hp hq => (h₂ _ _ _ _ _ _ hi hj hk hp hq).trans hle⟩

variable {n : Counts} {w t : Time} {z v b γ c A : ℝ}

lemma Control.upper (h : Control n w t z v b γ c A) {x y q : ℤ}
    (hq : q ∈ weightsAt n Upright.M w (w+t) x y) (hy : |(y:ℝ)-z| ≤ b^2) :
    ((q:ℝ)-(t:ℝ)*v)/b ≤ A := by
  obtain ⟨cs,hr⟩ := hq
  have hs : Route n Upright.M (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  have ht := (h x y q cs hr hy).1 (w+t) false y ⟨by simp,le_rfl⟩
    ⟨[],cs,0,q,hs,hr,rfl,(add_zero _).symm⟩
  simpa using ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {w t : Time} {ε A z v b γ c D L e : ℝ}

def Upper (n : Counts) (w t : Time) (z v b D A : ℝ) : Prop :=
  ∀ x y q : ℤ, q ∈ weightsAt n Upright.M w (w+t) x y → |(y:ℝ)-z| ≤ D*b^2 →
    ((q:ℝ)-(t:ℝ)*v)/b ≤ A

def Speed (n : Counts) (w t : Time) (z v b L D e : ℝ) : Prop :=
  ∀ x y q : ℤ, q ∈ weightsAt n Upright.M w (w+t) x y → |(y:ℝ)-z| ≤ D*b^2 →
    -L ≤ ((q:ℝ)-(t:ℝ)*v)/b → ((x:ℝ)-y)/b^2 ≤ 1+e

/-- Width b², counting repeated mesh sites. The one-cut bound of B09
dominates each reward without the nonnegative displacement term. -/
lemma upper_budget (hb : 0 < b)
    (h : ∀ u : ℝ, Budget P ε (fun ω => Control (N ω) w t u v b γ c A)) :
    Budget P ((gridCount D 4:ℝ)*ε) (fun ω => Upper (N ω) w t z v b D A) := by
  have hh := budget_range (m := gridCount D 4) fun i _ => h (rightSite z D 4 b i)
  refine hh.mono le_rfl ?_
  intro ω ho x y q hq hy
  obtain ⟨i,hi,hle,hgap⟩ := grid_mesh (by norm_num : (0:ℝ) < 4) hb hy
  apply (ho i (Finset.mem_range.mp hi)).upper hq
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
  simpa using hgap

lemma speed_budget
    (h : P.real (Excess.excessSet N v b w t z L D e) ≤ ε) :
    Budget P ε (fun ω => Speed (N ω) w t z v b L D e) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro ω hn
  by_contra he
  apply hn
  intro x y q hq hy hu
  exact le_of_not_gt fun hd => he ⟨x,y,q,hq,hy,hu,hd⟩

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
