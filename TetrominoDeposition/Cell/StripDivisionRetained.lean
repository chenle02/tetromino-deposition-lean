/-
Le Chen. Use the same plans and versions for truncation and visits. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionVersions
public import TetrominoDeposition.Cell.StripDivisionCost
public import TetrominoDeposition.Cell.StripVisitsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma retained {H : ℝ} (cost : Costs H) {α : unitInterval} {ρ : Measure Film}
    [IsProbabilityMeasure ρ] (hc : MarkedClocks α ρ frames flags)
    {j n W L K : ℕ} {T s l : Time} {v : ℝ → ℝ} {F : Set Film}
    {r u ν m z q S S₁ w₀ w₁ C₀ C D π : ℝ} {b : Bool}
    (ht : (j:Time)*s = T) (hs : (n:Time)*l = s) :
    let A := base H
    let R := periodRatio H
    let B := A^2*S₁
    let G := rampTail b m z q ∘ recordScore T u
    let t := fun i : Fin j => (i.val:Time)*s
    let h := fun k : Fin n => (k.val:Time)*l
    let a := fun i k => t i+h k
    let I := fun i => parentTest ρ tape (recordScore T u) b m z q (t i) s ∘ tape
    let Y := fun i k => clippedChild ρ tape G (t i) s (h k) l B
    let V := fun i k => averageSlide (Y i k) (a i k) l W L ∘ tape
    (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R → A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
    1 ≤ R → 1 ≤ C → D ≤ C → 7*C₀ ≤ C → 0 ≤ π → 0 ≤ S → 0 < S₁ →
    0 ≤ B → B ≤ 2*S → 0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ < (K:ℝ)*W →
    MeasurableSet F → ρ.real F ≤ R^(-(12000:ℝ))*π →
    (∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v r u ν
      C₀ A R S₁ w₁ w₀ T l (j*n)) →
    MemLp (G ∘ tape) 2 ρ →
    sideMass ρ (recordScore T u ∘ tape) b m ((1-3/q)*z) ≤ C*π →
    (∀ i, (∫ f, I i f ∂ρ) ≤ C*π) →
    (∀ i, ρ.real {f | I i f = 1 ∧ fromMedian b m (recordScore T u (tape f)) ≤
      (1-3/q)*z} ≤ C*R^(-(10000:ℝ))*π) →
    (∀ i k, childChanges ρ α T (a i k) l u b m z q B R π D S) →
    (∀ i k, (∫ f, (Y i k ∘ tape) f ^ 2 ∂ρ) ≤ C*π*B^2) →
    ∃ d : Fin j → Fin n → ℤ → ℝ,
      (∀ i k, |pairing ρ (G ∘ tape) (I i * V i k) - ∑ x ∈ shifts K, d i k x| ≤
        omitted C R S π) ∧
      (∑ p ∈ (Finset.univ : Finset (Fin j)) ×ˢ
        ((Finset.univ : Finset (Fin n)) ×ˢ shifts K), |d p.1 p.2.1 p.2.2|) ≤
        200*C^2*A^(-(10:ℝ))*S₁^2*π*j*n +
          48*C*R^(-(7988:ℝ))*S^2*π + 96*(C+1)*R^(-(9988:ℝ))*S^2*π := by
  intro A R B G t h a I Y V hn hj hL hK hR hC hd hC₀ hπ hS hS₁ hb hB hw hW hw₀
    hcut hf hm hr hg h₃ hi hi' he hy
  have hw' : 0 < W := by exact_mod_cast hw.trans_le hW
  obtain ⟨p,hp,visits⟩ := stripVisits T s l j n ν ht hs
  choose w hwm hwb hwi hwp hwx using fun i => flags_for hc T (t i) u b m z q hs (p i) (hi i)
  choose Z hzm hze hzu hzp using fun i k =>
    version hc (t i) hs k (p i k) (hp i k).1 hw' L G hb hg (hy i k)
  have hzb := fun i k => (hze i k).mono fun _ h' => h'.2
  let d := fun i k x => pairing ρ (G ∘ tape) (w i * filmDiff ρ (a i k) l (p i k) W L (Z i k) x)
  refine ⟨d,fun i k => single hC hd hR hπ hb hB hc ht hs i k hw' hcut hw₀ hf hm hr
    (hp i k).1 (hp i k).2 (he i k) (hwm i) (hwb i) (hwi i) (hwx i k)
    (hzm i k) (hzb i k) (hzu i k) (hzp i k),?_⟩
  obtain ⟨hu,hpU,_,hvis⟩ := visits α ρ hc u b m z q B R π C S W L K hw' hb hB hR hπ hC
    (triples hR hj hK) h₃ hi' (fun i k => enlarge hd hR hπ hS (he i k)) F hf hm w Z
    (fun i => ⟨hwm i,hwb i,hwi i,hwx i⟩) (fun i k => ⟨hzm i k,hzb i k⟩)
  have hv := cost j n W L K T s l S₁ w₀ w₁ C₀ C π hn hs ht hS₁ hw hW hL hK hC hC₀ hπ
    α ρ hc v r u ν _ G hu hpU (.of_forall fun f h' => hr f h'.2) hg p w Z
    (fun i k => (hp i k).1) (fun i => ⟨hwm i,hwb i,hwp i,hwx i⟩)
    (fun i k => ⟨hzm i k,hze i k⟩)
  exact hvis.trans (add_le_add (add_le_add hv le_rfl) le_rfl)

end StripDivision

end TetrominoDeposition.Cell
