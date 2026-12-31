/-
Le Chen. T:sh-order, I13e–g. D1. One passing set, including all compatible sequential
runs. Book, Chapter 20. Adapts Sh.AnchorCrossings.Prepared.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.NewTests
public import TetrominoDeposition.Sh.UprightCrossings.ArrayLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
  {Φ : ℝ → ℝ → ℝ} {q C δ M u : ℝ} {k : ℕ}

def Passed (w : p.Trials μ M ν) (X : ι → Clock) (x : p.Idx → V) :=
  (∀ b i, Adds (Trials.pts w b (X i) (x b)) (X i) (Trials.run w b (X i) (x b)) ∧
    p.success b (Trials.run w b (X i) (x b)).1) ∧
  ∀ F ∈ p.choices, ∀ i, Compose.Pass (Trials.run w) F.toList (X i) x

def Prepared (w : p.Trials μ M ν) (Θ : Measure (ι → Clock)) (c η : ℝ) : Prop :=
  ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
    (∀ X Y, p.Same X Y → (X ∈ G ↔ Y ∈ G)) ∧
    ∃ A : Set ((ι → Clock) × (p.Idx → V)), MeasurableSet A ∧
      ∀ X ∈ G, (∀ i, p.input c (X i).1) ∧ (∀ i j, Agree p.core (X i).1 (X j).1) ∧
        1/2 ≤ (Measure.pi fun _ : p.Idx => ν).real {x | (X,x) ∈ A} ∧
        ∀ x, (X,x) ∈ A → Passed w X x

namespace Ready

variable (r : p.Ready μ g Φ q C k δ M u) (w : p.Trials μ M ν) {η : ℝ}

lemma prepare [Fintype ι] (hη : 0 < η) (hu : u = Lines.load (loadFactor p.D p.d C η) p.K)
    (hι : Fintype.card ι ≤ 4) (hΘ : Coupled Θ μ p.core) : Prepared w Θ r.an.c η := by
  let ρ := Measure.pi fun _ : p.Idx => ν
  have hh := (((r.inputs (ν := ρ) hΘ).both (r.fit.commonCodes hΘ)).both
    ((r.changed hι hΘ w).both (Trials.passes w r.fit hι hΘ)))
  have h₀ := r.fit.allowance r.an.hC hη _ hι
  have hb : (Fintype.card ι * (Fintype.card p.Runs * (C*Real.exp (-u)) +
        Fintype.card p.Idx * (C*Real.exp (-u))) + 0) +
      (Fintype.card p.Idx * (Fintype.card ι * (C*Real.exp (-u))) + 0) ≤ η/2 := by
    have eq : (Fintype.card p.Runs:ℝ) = (p.K:ℝ)^2 := by simp [Runs,pow_two]
    rw [add_zero,add_zero,eq,hu]
    exact h₀
  obtain ⟨G,hm,hp,hl,A,hA,hg⟩ := hh.half hb
  refine ⟨G,hm,hp,hl,A,hA,?_⟩
  intro X hX
  obtain ⟨hs,ha⟩ := hg X hX
  obtain ⟨x,hx⟩ : {x | (X,x) ∈ A}.Nonempty :=
    nonempty_of_measureReal_ne_zero ((by norm_num : (0:ℝ) < 1/2).trans_le hs).ne'
  obtain ⟨hi,he⟩ := (ha x hx).1
  exact ⟨hi,fun i j => r.fit.core_agree (hi i) (hi j) (he i j),hs,fun y hy => (ha y hy).2⟩

lemma tests (hη : 0 < η) (hu : u = Lines.load (loadFactor p.D p.d C η) p.K)
    (w : p.Trials μ M ν) : p.tests μ r.an.c M η := by
  refine ⟨V,inferInstance,ν,inferInstance,Trials.pts w,Trials.run w,
    fun b => ⟨Trials.ch w b,Trials.mark w b⟩,?_⟩
  intro ι _ hι Θ _ hΘ
  obtain ⟨G,hm,hp,hl,A,hA,hg⟩ := r.prepare w hη hu hι hΘ
  refine ⟨fun b => ((w b).law ι hι Θ hΘ).2,G,hm,hp,hl,A,hA,?_⟩
  intro X hX
  obtain ⟨hx,he,hl,ha⟩ := hg X hX
  exact ⟨hx,he,hl,fun x h => (ha x h).1⟩

end Ready

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
