/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Uniqueness of the site
and the two rewards at a cut. Adapted from Cell.StripPathUnique and Cell.PhysicalModulusCuts.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofData

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

/-- Two routes on the same window reading prefixes of one word stop together. -/
lemma prefix_agree {n : Counts} {s : Time} {w : Set Time}
    {x y z d q : ℤ} {l cs : List ℤ} (h : Route n Upright.M s y w l x q)
    (h' : Route n Upright.M s y w cs z d)
    {e f : List ℤ} (he : l ++ e = cs ++ f) : x = z ∧ q = d := by
  induction h generalizing cs z d with
  | stop no =>
    cases h' with
    | stop => exact ⟨rfl,rfl⟩
    | step ht hf hh => exact (no _ ht ⟨_,_,hf,hh⟩).elim
  | @step y w u i g c l x q hu hf hh hl hc _ ih =>
    cases h' with
    | stop no => exact (no _ hu ⟨_,_,hf,hh⟩).elim
    | @step _ _ v i' g' c' l' z d' hv hf' hh' hl' hc' ht' =>
      have ht := le_antisymm (hl' _ hu ⟨_,_,hf,hh⟩) (hl _ hv ⟨_,_,hf',hh'⟩)
      subst v
      have hi : y = i := by
        rw [← hf.2] at hh
        change y-i ∈ footprint bar at hh
        exact sub_eq_zero.mp (Finset.mem_singleton.mp (Upright.data.1 ▸ hh : y-i ∈ ({0}:Finset ℤ)))
      have hi' : y = i' := by
        rw [← hf'.2] at hh'
        change y-i' ∈ footprint bar at hh'
        exact sub_eq_zero.mp (Finset.mem_singleton.mp (Upright.data.1 ▸ hh' : y-i' ∈ ({0}:Finset ℤ)))
      subst i i'
      have hg : g = g' := hf.2.symm.trans hf'.2
      subst g'
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨rfl,rfl⟩ := ih ht' he
      exact ⟨rfl,rfl⟩

/-- Two ordinary cuts at the same r of the same route word give the same junction site
and weights, via prefix_agree on the shared later window Ioc r t. -/
lemma modOrdCut_unique_at {n : Counts} {s r t : Time}
    {cs : List ℤ} {x y q p₁ p₂ : ℤ}
    (h₁ : modOrdCut n Upright.M s t cs x y q r p₁)
    (h₂ : modOrdCut n Upright.M s t cs x y q r p₂) : p₁ = p₂ := by
  obtain ⟨l₁, es₁, dB₁, dA₁, hl₁, he₁, hcs₁, hq₁⟩ := h₁
  obtain ⟨l₂, es₂, dB₂, dA₂, hl₂, he₂, hcs₂, hq₂⟩ := h₂
  have hcat : l₁ ++ es₁ = l₂ ++ es₂ := by rw [← hcs₁, ← hcs₂]
  have ha := prefix_agree hl₁ hl₂ hcat
  exact ha.1

end Modulus

end TetrominoDeposition.Sh.Upright.Ratios
