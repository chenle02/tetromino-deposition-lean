/-
Le Chen. Integrate the retained visits by the marked sibling estimate. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedClosure
public import TetrominoDeposition.Cell.StripCostClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

def Costs (H : ℝ) : Prop :=
    let A := base H
    let R := periodRatio H
    ∀ (j n W L K : ℕ) (T s l : Time) (S w₀ w₁ C₀ C π : ℝ),
      (n:ℝ) = A^2000 → (n:Time)*l = s → (j:Time)*s = T →
      0 < S → 0 < w₁ → w₁ ≤ W → A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
      1 ≤ C → 7*C₀ ≤ C → 0 ≤ π →
      let t := fun i : Fin j => (i.val:Time)*s
      let h := fun k : Fin n => (k.val:Time)*l
      let a := fun i k => t i + h k
      let B := A^2*S
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        ∀ (v : ℝ → ℝ) (r u ν : ℝ) (U : Set Film) (Φ : Catalogue → ℝ),
          NullMeasurableSet U ρ → ρ.real U ≤ C*π →
          (∀ᵐ f ∂ρ, f ∈ U → partitionControl (frames f) (marks (flags f))
            v r u ν C₀ A R S w₁ w₀ T l (j*n)) →
          MemLp (Φ ∘ tape) 2 ρ →
          ∀ (p : Fin j → Fin n → SlideList) (w : Fin j → Film → ℝ)
            (Z : Fin j → Fin n → Counts × Bits → ℝ),
            (∀ i k, endsBy (p i k) l) →
            (∀ i, Measurable (w i) ∧ (∀ f, w i f = 0 ∨ w i f = 1) ∧
              ρ.real {f | w i f = 1} ≤ C*π ∧
              ∀ k f g, w i (refreshChild (a i k) l (p i k) f g) = w i f) →
            (∀ i k, Measurable (Z i k) ∧ (∀ᵐ f ∂ρ,
              Z i k (frames f,flags f) = clippedChild ρ tape Φ (t i) s (h k) l B (tape f) ∧
              |Z i k (frames f,flags f)| ≤ 2*B)) →
            let D := fun i k => filmDiff ρ (a i k) l (p i k) W L (Z i k)
            let E := fun i k => filmVisit T (a i k) l u ν W
            let J := (Finset.univ : Finset (Fin j)) ×ˢ
              ((Finset.univ : Finset (Fin n)) ×ˢ shifts K)
            let V := fun f => ∑ p ∈ J, (E p.1 p.2.1 p.2.2).indicator
              (fun e => w p.1 e * |D p.1 p.2.1 p.2.2 e|) f
            2*B * (∫ f in U, V f ∂ρ) ≤ 200*C^2*A^(-(10:ℝ))*S^2*π*j*n

lemma visit_cost : ∀ᶠ H : ℝ in atTop, Costs H := by
  filter_upwards [stripMarked,eventually_ge_atTop (0:ℝ)] with H hH h0
  unfold Costs
  intro A R j n W L K T s l S w₀ w₁ C₀ C π hn hs ht hS hw hW hL hK hc hC hπ t h a B
    α ρ _ hρ v r u ν U Φ hu hmass hr hΦ p w Z hp hf hz D E J V
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) h0
  obtain ⟨_,h₁,h₂,h₃⟩ := hH j n W L K T s l S w₀ w₁ C₀ C π hn hs ht hS hw hW hL
    hK hc hC hπ α ρ hρ v r u ν U Φ hu hmass hr hΦ p w Z hp
    (fun i => ⟨(hf i).1,(hf i).2.2⟩) hz
  let F := fun i => {f | w i f = 1}
  have he (i : Fin j) (f : Film) : (F i).indicator (fun _ => (1:ℝ)) f = w i f := by
    rcases (hf i).2.1 f with h | h <;> simp [F,Set.indicator,h]
  have q := stripCost Film ρ j n K A S C π hA hS hc hπ U F E D hu h₁ h₂ h₃
  simpa only [V,J,Finset.sum_product,he] using q

end StripDivision

end TetrominoDeposition.Cell
