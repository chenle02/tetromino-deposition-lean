/-
Le Chen. T:sh-order, I13e–g. D3. A common collection at large K and r. Book, Chapter 20.
Adapts Sh.AnchorCrossings.CollectionOrder.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Choices
public import TetrominoDeposition.Sh.UprightCrossings.FineScale

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

open Variables (Scales)
open Filter

/-- Deterministic D3. For each successful array and each set of lines there
is one collection for all systems. The saving is fixed before the origin.
The conclusion applies to every realization of the selected union. -/
theorem collectionOrder {S : Scales} {g : ℝ → ℝ} {d D δ H e c C A J : ℝ}
    (hS : S.Physical g) (hd : 0 < d) (hd' : d ≤ 1) (hD : 2 ≤ D)
    (hδ : δ ∈ Ioo (0:ℝ) 1) (hH : D+1 < H) (he : e ∈ Ioo 0 (δ/20))
    (hc : 0 < c) (hC : 5 ≤ C) (hA : 1 ≤ A) (hJ : 1 ≤ J) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧
      ∀ b : Budget, b.L = C*Real.log (2*K:ℝ)^C → b.H false ≤ b.R₁ →
        b.H true ≤ b.R₂ → b.R₂ ≤ J*(1+Real.log (2*K:ℝ))^J →
      ∀ r : ℝ, r₀ ≤ r → ∃ σ : ℝ, 10*H ≤ σ ∧ σ ≤ 4*b.R₁*K ∧
        ∀ (a : ℝ) (x : ℤ) (v : ℝ), let p : Panels := ⟨⟨S,v,r,d,D,a,x⟩,K,b,A⟩
        p.choices.Nonempty ∧ p.choices.card ≤ Panels.listBound d D K ∧
        ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
        ∀ X : ι → Clock, (∀ i, p.input c (X i).1) → (∀ i j, Agree p.core (X i).1 (X j).1) →
        ∀ U : p.Idx → Points, p.Samples U →
          (∀ b i, ∃ Y, Adds (U b) (X i) Y ∧ p.success b Y.1) →
        ∀ k : ℕ, k ≤ 2 → ∀ z : Fin k → Datum, Allowed p.D δ p.d z →
          ∃ F ∈ p.choices, ∀ i Y, Adds (⋃ b ∈ F, U b) (X i) Y →
            p.succeeds z e σ H (⋃ b ∈ F, U b) Y.1 := by
  obtain ⟨θ,-,h⟩ := Panels.fine_scale hS hd hd' hD hδ hH he hc hC hA hJ
  obtain ⟨K₀,hk⟩ := eventually_atTop.1 h
  refine ⟨K₀,(hk K₀ le_rfl).1,?_⟩
  intro K hK
  obtain ⟨r₁,hr⟩ := eventually_atTop.1 (hk K hK).2
  refine ⟨max S.t₀ r₁,le_max_left _ _,?_⟩
  intro b hL h₁ h₂ h₃ r hr'
  have hw (a : ℝ) (x : ℤ) (v : ℝ) :=
    (hr r ((le_max_right _ _).trans hr')).2 a x v b hL h₁ h₂ h₃
  refine ⟨(Panels.mk ⟨S,0,r,d,D,0,0⟩ K b A).gain,(hw 0 0 0).2.1,(hw 0 0 0).2.2,?_⟩
  intro a x v p
  have f := (hw a x v).1
  refine ⟨p.choices_nonempty,f.choices_bound,?_⟩
  intro ι _ hi X hin he' U hs hx k hkk z hz
  obtain ⟨F,hF,hyes⟩ := f.collection hi X hin he' hs hx hkk hz
  exact ⟨F,Panels.mem_choices.mpr hF,hyes⟩

end TetrominoDeposition.Sh.Upright.Crossing
