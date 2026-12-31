/-
Le Chen. Locality of a single change on regular records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Draw
public import TetrominoDeposition.Shells.Count.PackProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {b L h : ℝ} {X X' : AxisZ} {a a' : Centre}

lemma scale_room (hr : 0 < r) (hp : Packed N r W D z) (j : I) : Room N r (z j) :=
  ⟨hr,(hp.1 j).1,(hp.1 j).2⟩

lemma scale_off (g : Good v r B W C a b L h X X') (hr : 0 < r)
    {t : ℝ} {m : Tag} (ho : ¬ InBox r W a t m.1) :
    Launch X t m ↔ Launch X' t m := by
  refine ⟨g.mono _ _,fun ht => ?_⟩
  by_contra hn
  obtain ⟨⟨hl,hu⟩,hm⟩ := g.extra _ _ ht hn
  apply ho
  exact ⟨⟨hl.le,by linarith only [hr,g.span,hu]⟩,
    le_trans (show |(m.1 : ℝ)-a.2| ≤ W from hm) (by linarith only [g.width])⟩

omit [Fintype I] in
lemma scale_outside (g : Good v r B W C (z i) b L h X X') (hr : 0 < r) :
    Outside r W z X X' :=
  fun _ _ h => scale_off g hr (h i)

lemma scale_preserve {μ : Measure AxisZ} (hg : Tests μ r W ξ G')
    (g : Good v r B W C a b L h X X') (hr : 0 < r)
    (ho : ¬ Overlaps r W a' a) (hm : X ∈ G' a') : X' ∈ G' a' := by
  have he := (hg a').2.1 X X' g.old g.new (fun t ht m hs =>
    scale_off g hr (fun h => ho ⟨t,m.1,⟨ht,hs⟩,h⟩))
  exact Eq.mp he hm

def ScaleMove (v r B W C K : ℝ) : Prop :=
  ∀ {N : ℝ} {z : Centre} {X Y : AxisZ} {b L h : ℝ} {a : Rewards},
    Good v r B W C z b L h X Y → Room N r z → L ≤ K*B → Reached N Y a →
    Evidence v N r B W C z X a → AfterTest N r B W C z Y a ∧
      ∀ z', Room N r z' → Evidence v N r B W C z' X a → Evidence v N r B W (K+6*C) z' Y a

end TetrominoDeposition.Shells.Count
