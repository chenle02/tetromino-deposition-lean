/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Take the conditional half-event at a live radius
with any additional consequence of retention. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofLocalTest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Schedule

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)
open Films (Sees)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {s : Schedule} {d : Data}
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {X : Ω × Ω → AxisZ}
  {ρ ζ σ t : ℝ} {G : ℝ → Count.Centre → Set AxisZ} {I T : Events}
  {γ b₀ : ℝ} {k : ℕ}

/-- This statement covers both the single radius and the pair. For the latter
the event includes the failure at the larger radius, read on the same filled axis. -/
lemma live_half (hs : S.Physical g) (hd : Regime S ρ ζ d) (hr : Room S d ρ t)
    (h : Signals μ S s d ρ σ G I T) (hx : MeasurePreserving X (P.prod P) μ)
    {x : Ω × Ω} {o : Cut} {p : Bool → History} {i : ℕ}
    (ho : o ∈ bulk d.n d.H ρ) (hi : i ∈ scales ρ d.n) (hl : s.live S P N d o (N x.2) p i)
    (hxy : ∀ᵐ y ∂P.prod P, Renewal S d s.D i (coord S o (radius i)) (N x.2) (N y.2) (X x) (X y))
    {A : Set AxisZ} (hA : MeasurableSet A)
    (he : ∀ Z, RegularAxis Z → FiniteSearch Z → Z ∈ I i (coord S o (radius i)) →
      ∀ n, good n → Sees d.H 0 n Z →
        (boxAt d S s.D o (radius i)).Keep (N x.2) n s.C₆ s.C₇ p → Z ∈ A) :
    X x ∈ (cylinders S s.D).half μ i (coord S o (radius i)) A := by
  let a := coord S o (radius i)
  have ha : a ∈ mesh S d ρ (radius i) := in_mesh hd ho
  have room := (hr i hi).2.2 a ha
  obtain ⟨E,hEm,hEp,hE⟩ := hl.2.1
  have hG := h.local_test i hi (countCentre S (radius i) a)
  refine half_of hx hA (two_tests hx hG.1 hG.2.2 hEm hEp ?_)
  filter_upwards [hxy] with y hy hyE hyG
  obtain ⟨hf,⟨n,hn⟩,hp⟩ := hE y.2 hyE
  obtain ⟨hc,hk⟩ := hl.2.2 _ n hf hn (hp n hn)
  have hz := hy.see n hn
  have hreg : RegularAxis (renew (cylinders S s.D) i a (X x) (X y)) := fill_safe _ _ _ hy.safe
  refine he _ hreg hy.search ?_ n hn.1 hz hk
  refine h.record i hi a ha _ hreg ?_ ?_
  · exact renew_local hs s.margin (hr i hi).2.1 (h.local_test i hi) hy.safe hyG
  · exact Slab.evidence (Q := boxAt d S s.D o (radius i)) hn.1 hz room hc

lemma track (hs : S.Physical g) (hd : Regime S ρ ζ d) (hr : Room S d ρ t)
    (h : Signals μ S s d ρ σ G I T) (hx : MeasurePreserving X (P.prod P) μ)
    (hsep : s.Separated S γ k) (hg : γ ≤ 1) (hσ : 2*γ ≤ σ)
    {x : Ω × Ω} (hxy : ∀ j a, ∀ᵐ y ∂P.prod P, Renewal S d s.D j a (N x.2) (N y.2) (X x) (X y)) :
    let b := cylinders S s.D
    s.tracked S P N d ρ b₀ γ k (b.first μ I) (b.child μ I T) x.2 (X x) := by
  intro b o ho p hw j hj hl hf a
  have ha : a j ∈ mesh S d ρ (radius j) := in_mesh hd ho
  constructor
  · have h₁ := live_half hs hd hr h hx (x := x) ho hj hl (hxy j (a j))
      (h.measI j (a j)) (fun _ _ _ hI _ _ _ _ => hI)
    rw [Boxes.first,indicator_of_mem h₁]
    exact le_rfl
  intro i hi hl' hij
  obtain ⟨hin,hkeep⟩ := hsep.pair hs hg hσ (hr i hi).2.1 hij hw hl.1 hl'.1 hf
  have h₁ : b.In i (a i) j (a j) := nested_in (d := d) hs s.margin hin
  have h₂ := live_half hs hd hr h hx (x := x) ho hi hl' (hxy i (a i))
    ((h.measI i (a i)).inter (h.measT j (a j))) (fun Z hz hz' hI n hn hsee hk =>
      ⟨hI,h.fail j hj (a j) ha Z hz hz' n hn hsee (hkeep n hk)⟩)
  rw [Boxes.child,ite_eq_left h₁,indicator_of_mem h₂]
  exact le_rfl

end TetrominoDeposition.Sh.Upright.Refill.Schedule
