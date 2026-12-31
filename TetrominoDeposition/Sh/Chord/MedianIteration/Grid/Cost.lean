/-
Le Chen. P:sh-chord A4c. Integrate retained strip visits on the common event. Book, Chapters
14 and 20. Adapted from Cell/StripMarkedClosure and StripDivisionCost.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Grid.Bounds
public import TetrominoDeposition.Sh.Chord.MedianIteration.Grid.Parent
public import TetrominoDeposition.Sh.Chord.MedianIteration.Avoiding.Events
public import TetrominoDeposition.Cell.StripHitsClosure
public import TetrominoDeposition.Cell.StripCostClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (base periodRatio SlideList endsBy clippedChild shifts stripMark stripHit markLength)

def Costs (H : ℝ) : Prop :=
    let A := base H
    let R := periodRatio H
    ∀ (j n W L K : ℕ) (T s l : Time) (S w₀ w₁ C₀ C π : ℝ),
      (n:ℝ) = A^2000 → (n:Time)*l = s → (j:Time)*s = T →
      0 < S → 0 < w₁ → w₁ ≤ W → A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
      1 ≤ C → 13*C₀ ≤ C → 0 ≤ π →
      let t := fun i : Fin j => (i.val:Time)*s
      let h := fun k : Fin n => (k.val:Time)*l
      let a := fun i k => t i + h k
      let B := A^2*S
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Film) [IsProbabilityMeasure ρ],
        Inputs μ ρ frames flags →
        ∀ (v : ℝ → ℝ) (m₀ r u ν : ℝ) (U : Set Film) (Φ : Catalogue → ℝ),
          NullMeasurableSet U ρ → ρ.real U ≤ C*π →
          (∀ᵐ f ∂ρ, f ∈ U → markControl (frames f) (flags f)
            v m₀ r u ν C₀ A R S w₁ w₀ T l (j*n)) →
          MemLp (Φ ∘ tape) 2 ρ →
          ∀ pick : Pick, selected ρ T (m₀+u) pick →
          ∀ (p : Fin j → Fin n → SlideList) (w : Fin j → Film → ℝ)
            (Z : Fin j → Fin n → Catalogue → ℝ),
            (∀ i k, endsBy (p i k) l) →
            (∀ i, Measurable (w i) ∧ (∀ f, w i f = 0 ∨ w i f = 1) ∧
              ρ.real {f | w i f = 1} ≤ C*π ∧
              ∀ k f g, w i (refreshChild (a i k) l (p i k) f g) = w i f) →
            (∀ i k, Measurable (Z i k) ∧ (∀ᵐ f ∂ρ,
              Z i k (tape f) = clippedChild ρ tape Φ (t i) s (h k) l B (tape f) ∧
              |Z i k (tape f)| ≤ 2*B)) →
            let D := fun i k => filmDiff ρ (a i k) l (p i k) W L (Z i k)
            let E := fun i k x => visit T (a i k) l ν W x pick
            let J := (Finset.univ : Finset (Fin j)) ×ˢ
              ((Finset.univ : Finset (Fin n)) ×ˢ shifts K)
            let V := fun f => ∑ p ∈ J, (E p.1 p.2.1 p.2.2).indicator
              (fun e => w p.1 e * |D p.1 p.2.1 p.2.2 e|) f
            2*B * (∫ f in U, V f ∂ρ) ≤ 200*C^2*A^(-(10:ℝ))*S^2*π*j*n

lemma visit_cost : ∀ᶠ H : ℝ in atTop, Costs H := by
  filter_upwards [Grid.budgets] with H hb
  unfold Costs
  intro A R j n W L K T s l S w₀ w₁ C₀ C π hn hs ht hS hw hW hL hK hc hC hπ t h a B
    μ _ ρ _ hρ v m₀ r u ν U Φ hu hmass hr hΦ pick hsel p w Z hp hf hz D E J V
  have hA : 1 ≤ A := hb.1
  have hW' : 0 < W := by exact_mod_cast hw.trans_le hW
  have hmax := hb.2 n L K S hn hS hL hK
  have q (i : Fin j) := Grid.parent (C := C) (π := π) hρ (t i) hmax hA hS hs hW' hΦ (p i) (w i) (Z i)
    (hp i) ⟨(hf i).1,(hf i).2.2⟩ (hz i)
  have hm (i : Fin j) (k : Fin n) (x : ℤ) : NullMeasurableSet (E i k x) ρ :=
    visit_null hρ hsel (a i k) l ν W x
  let F := fun i => {f | w i f = 1}
  let M := fun i => stripMark (D i) A S
  have hh := stripHits Film ρ j n K A C π hA hc hπ U F E M hu hmass
    (fun i => ⟨(q i).2.1,(q i).1.1,(q i).1.2,
      fun k x _ => ⟨hm i k x,(((q i).2.2 k).1 x).1⟩⟩) (by
        filter_upwards [hsel.2,hr] with f hopt hpart hU
        exact Grid.allowances (pick := pick) (f := f) hs ht hw hW hA hC hopt (hpart hU))
  have he (i : Fin j) (f : Film) : (F i).indicator (fun _ => (1:ℝ)) f = w i f := by
    rcases (hf i).2.1 f with h | h <;> simp [F,Set.indicator,h]
  have hcost := stripCost Film ρ j n K A S C π hA hS hc hπ U F E D hu
    (fun i => ⟨(q i).2.1,fun k =>
      ⟨fun x _ => ⟨hm i k x,(((q i).2.2 k).1 x).2⟩,hh.1 i k,((q i).2.2 k).2⟩⟩)
    hh.2.1 hh.2.2
  simpa only [V,J,Finset.sum_product,he] using hcost

end TetrominoDeposition.Sh.Link.Marked
