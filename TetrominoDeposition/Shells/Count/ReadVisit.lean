/-
Le Chen. Read disjointness, confinement and visits at all relevant layers. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

variable {N t r W C : ℝ} {z : Centre} {X : AxisZ} {i j : Script}

def earlySet (N t : ℝ) (i j : Script) := (atWindow N 0 t Eq i j)ᶜ
def narrowSet (N r W C : ℝ) (z : Centre) (i : Script) :=
  (atWindow N (z.1-8*r) (z.1+8*r) (fun x _ => x ∉ siteWindow z.2 (C*W)) i i)ᶜ
def visitSet (N r W : ℝ) (z : Centre) (i : Script) :=
  atWindow N z.1 (z.1+r) (fun x _ => x ∈ siteWindow z.2 (4*W)) i i

lemma earlySet_meas (N t : ℝ) (i j : Script) : MeasurableSet (earlySet N t i j) :=
  (atWindow_meas _ _ _ _ _ _).compl

lemma narrowSet_meas (N r W C : ℝ) (z : Centre) (i : Script) :
    MeasurableSet (narrowSet N r W C z i) :=
  (atWindow_meas _ _ _ _ _ _).compl

lemma visitSet_meas (N r W : ℝ) (z : Centre) (i : Script) :
    MeasurableSet (visitSet N r W z i) :=
  atWindow_meas _ _ _ _ _ _

lemma earlySet_iff (hx : RegularAxis X) (hi : X ∈ readSet (before 0) (after N) i)
    (hj : X ∈ readSet (before 0) (after N) j) :
    X ∈ earlySet N t i j ↔ Early t (fullPath N i X) (fullPath N j X) := by
  rw [earlySet,mem_compl_iff,atWindow_iff hx hi hj]
  constructor
  · rintro h c ht ⟨hc,_,he⟩
    exact h ⟨c,hc,⟨((whole_on (readHistory_valid hx hi)).mp hc).2.1,ht⟩,he⟩
  · rintro h ⟨c,hc,ht,he⟩
    exact h c ht.2 ⟨hc,hc,he⟩

lemma narrowSet_iff (hx : RegularAxis X) (hi : X ∈ readSet (before 0) (after N) i) :
    X ∈ narrowSet N r W C z i ↔ Narrow r W C z (fullPath N i X) := by
  rw [narrowSet,mem_compl_iff,atWindow_iff hx hi hi]
  exact ⟨fun h c hc ht => Classical.byContradiction fun hn => h ⟨c,hc,ht,hn⟩,
    fun h ⟨c,hc,ht,hn⟩ => hn (h c hc ht)⟩

lemma visitSet_iff (hx : RegularAxis X) (hi : X ∈ readSet (before 0) (after N) i) :
    X ∈ visitSet N r W z i ↔ Visit r W z (fullPath N i X) :=
  atWindow_iff hx hi hi _

end TetrominoDeposition.Shells.Count
