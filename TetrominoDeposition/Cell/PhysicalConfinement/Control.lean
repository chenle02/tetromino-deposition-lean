/-
Le Chen. The two modulus tests on a deterministic slab. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Budget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

/-- Keep the two conclusions of E:tt-modulus at a fixed threshold. -/
def Control (n : Counts) (a : Bits) (w t : Time) (z v b γ c A : ℝ) : Prop :=
  ∀ (x y q : ℤ) (cs : List ℤ),
    Route n (marks a) w y (Ioc w (w+t)) cs x q →
    |(y:ℝ)-z| ≤ b^2 →
    (∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w+t) →
      modCutPos n (marks a) w (w+t) cs x y q r e p →
      ((q:ℝ)-(t:ℝ)*v)/b + c * (|(p:ℝ)-y| / b^2) ≤ A) ∧
    (∀ (r₁ r₂ : Time) (e₁ e₂ : Bool) (p₁ p₂ : ℤ),
      r₁ ∈ Icc w (w+t) → r₂ ∈ Icc w (w+t) →
      modBackAge w t r₁ ≤ modBackAge w t r₂ →
      modCutPos n (marks a) w (w+t) cs x y q r₁ e₁ p₁ →
      modCutPos n (marks a) w (w+t) cs x y q r₂ e₂ p₂ →
      ((q:ℝ)-(t:ℝ)*v)/b + c * (|(p₂:ℝ)-p₁| /
        (b^2 * ((modBackAge w t r₂ - modBackAge w t r₁ + 1) / (t:ℝ)) ^ γ)) ≤ A)

lemma control_budget.{u} (h : PhysicalModulus.{u}) {α : unitInterval} {v B : ℝ → ℝ}
    (ha : 0 < (α:ℝ)) (hB : PhysicalScaleProps v B) (hf : FixedTailBounds.{u} α v B)
    (hs : ScaleShortfallInput.{u} α v B) :
    ∃ γ c C T : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ T ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits}, MarkedClocks α P N M →
      ∀ (A z : ℝ) (w t : Time), 1 ≤ A → T ≤ (t:ℝ) →
        Budget P (C * Real.exp (-(c*A))) fun ω =>
          Control (N ω) (M ω) w t z (v 0) (B t) γ c A := by
  obtain ⟨γ,c,C,T,_,_,hg,_,hc,hC,hT,_,_,_,hF⟩ := h α ha v B hB hf hs
  refine ⟨γ,c,C,T,hg,hc,hC,hT,?_⟩
  intro Ω _ P _ N M hm A z w t hA ht
  obtain ⟨F,_,_,hZ,hu⟩ := hF Ω P N M hm
  refine le_trans (real_event_le ?_) (hZ A hA z w t ht)
  filter_upwards [hu z w t ht] with ω hω hbad
  by_contra hn
  have hle := le_of_not_gt hn
  apply hbad
  intro x y q cs hr hy
  obtain ⟨h₁,h₂,_⟩ := hω x y q cs hr hy
  exact ⟨fun _ _ _ hi hp => (h₁ _ _ _ hi hp).trans hle,
    fun _ _ _ _ _ _ hi hj hk hp hq => (h₂ _ _ _ _ _ _ hi hj hk hp hq).trans hle⟩

variable {n : Counts} {a : Bits} {w t : Time} {z v b γ c A : ℝ}

lemma Control.upper (h : Control n a w t z v b γ c A) {x y q : ℤ}
    (hq : q ∈ weightsAt n (marks a) w (w+t) x y) (hy : |(y:ℝ)-z| ≤ b^2) :
    ((q:ℝ)-(t:ℝ)*v)/b ≤ A := by
  obtain ⟨cs,hr⟩ := hq
  have hs : Route n (marks a) (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  have ht := (h x y q cs hr hy).1 (w+t) false y ⟨by simp,le_rfl⟩
    ⟨[],cs,0,q,hs,hr,rfl,(add_zero _).symm⟩
  simpa using ht

end TetrominoDeposition.Cell.PhysicalConfinement
