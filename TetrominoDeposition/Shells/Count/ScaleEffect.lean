/-
Le Chen. Carry the old count across a successful change on a fixed exterior event. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ScaleLocal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {Y : Type u} [MeasurableSpace Y] {a : AxisZ × Y → Rewards}
  {H : Set (AxisZ × Y)} {μ : Measure AxisZ}

def ScaleAfter (N r B W C : ℝ) (a : AxisZ × Y → Rewards) (F : Centre → Set (AxisZ × Y)) :=
  ∀ z, MeasurableSet (F z) ∧ ∀ w, RegularAxis w.1 →
    (w ∈ F z ↔ AfterTest N r B W C z w.1 (a w))

lemma scale_effect {E E' F : Centre → Set (AxisZ × Y)}
    {b L h : ℝ} {X X' : AxisZ} {y : Y}
    (hC : 10 ≤ C) (hr : 0 < r) (hw : 2 ≤ W) (move : ScaleMove v r B W C K)
    (hp : Packed N r W D z) (ha : Exterior r W z a)
    (hH : Exterior r W z (fun w => w ∈ H))
    (hg : Tests μ r W ξ G') (hsub : ∀ c, G c ⊆ G' c)
    (he : ReadsEvidence v N r B W C a E) (he' : ReadsEvidence v N r B W (K+6*C) a E')
    (hf : ScaleAfter N r B W C a F)
    (g : Good v r B W C (z i) b L h X X') (hl : L ≤ K*B)
    (hm : (X,y) ∈ H ∩ (E (z i) ∩ Prod.fst ⁻¹' G (z i)))
    (ht : Reached N X' (a (X',y))) :
    (X',y) ∈ H ∩ F (z i) ∧
    tally G E z (X,y) ≤ tally G' E' z (X',y) + packCount C D := by
  have ho := scale_outside (z := z) (i := i) g hr
  have hb := ha X X' g.old g.new ho y
  have hh := hH X X' g.old g.new ho y
  have hin : Evidence v N r B W C (z i) X (a (X',y)) := by
    rw [← hb]
    exact ((he (z i)).2 (X,y) g.old).mp hm.2.1
  obtain ⟨h₀,h₁⟩ := move (N := N) (a := a (X',y)) g (scale_room hr hp i) hl ht hin
  refine ⟨⟨Eq.mp hh hm.1,((hf (z i)).2 (X',y) g.new).mpr h₀⟩,
    tally_le (w := (X,y)) (w' := (X',y)) (E := E) (E' := E') (G := G) (G' := G') hC hr hw hp i ?_⟩
  intro j hj hmem
  refine ⟨((he' (z j)).2 (X',y) g.new).mpr (h₁ (z j) (scale_room hr hp j) ?_),
    scale_preserve hg g hr hj (hsub (z j) hmem.2)⟩
  rw [← hb]
  exact ((he (z j)).2 (X,y) g.old).mp hmem.1

end TetrominoDeposition.Shells.Count
