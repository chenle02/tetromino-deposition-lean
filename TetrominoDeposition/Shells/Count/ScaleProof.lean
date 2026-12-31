/-
Le Chen. Induct on the exterior moment at one scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ScaleChange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

lemma scale_step {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hC : 10 ≤ C) (_hk : 1 ≤ K) (hr : 0 < r) (hw : 2 ≤ W)
    (d : ∀ c, Draw P f μ v r B W C ξ K c) (hg : Tests μ r W ξ G')
    (hu : Uniform P f μ v r B W (K+6*C) p D A G')
    (move : ∀ {N : ℝ} {z : Centre} {X Y : AxisZ} {b L h : ℝ} {a : Rewards},
      Good v r B W C z b L h X Y → Room N r z → L ≤ K*B → Reached N Y a →
      Evidence v N r B W C z X a → AfterTest N r B W C z Y a ∧
        ∀ z', Room N r z' → Evidence v N r B W C z' X a → Evidence v N r B W (K+6*C) z' Y a) :
    Uniform P f μ v r B W C (p+1) D
      (sumBound p A (2*ENNReal.ofReal K) (packCount C D)) (fun z => (d z).G ∩ G' z) := by
  intro Y _ ν _ N a ha
  let G (c) := (d c).G ∩ G' c
  have mg (c) : MeasurableSet (G c) := (d c).meas.inter (hg c).1
  have hsub (c) : G c ⊆ G' c := inter_subset_right
  obtain ⟨E,he⟩ := reads_evidence ha hc v N r B W C
  obtain ⟨E',he',hprev⟩ := hu Y ν N a ha
  obtain ⟨F,hf⟩ := reads_after ha N r B W C
  refine ⟨E,he,?_⟩
  intro I _ z hp hext ht
  have hm := scale_after_bound (ν := ν) (a := a) (F := F) (B := B) ho hC hr hw hp hf
  refine moment_step mg (fun c => (he c).1) (fun c => (hg c).1)
    (fun c => (he' c).1) (fun c => (hf c).1) hm (hprev I z hp hext ht) ?_
  intro H mH hH i
  exact scale_change ho ha hC hr hw move hp hext ht hg hsub he he' hf mg H mH hH i
    (d (z i)) inter_subset_left p

end TetrominoDeposition.Shells.Count
