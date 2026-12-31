/-
Le Chen. One change enforces the output test and enlarges the other tests. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.Early
public import TetrominoDeposition.Shells.Count.OtherProof
public import TetrominoDeposition.Shells.Count.LateProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma original_value (hp : Contender (whole N X) (price f j) h p) :
    ∃ m : ℝ, Maximum (whole N X) (price f j) ↑m := by
  obtain ⟨_,⟨m,_,hm,_⟩,_⟩ := hp
  exact ⟨m,hm⟩

lemma move_evidence (hk : 1 ≤ K)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z) (hl : L ≤ K*B)
    (ha : Reached N Y f) (he : Evidence v N r B W C z X f) :
    AfterTest N r B W C z Y f ∧
      ∀ z', Room N r z' → Evidence v N r B W C z' X f →
        Evidence v N r B W (K+6*C) z' Y f := by
  obtain ⟨p,hdis,hp⟩ := he
  choose m hm using fun j => original_value (hp j).1
  choose n hn using ha
  have o (j) : Original v N r B W C z X f j (m j) (p j) :=
    ⟨hm j,(hp j).1,(hp j).2.1,(hp j).2.2⟩
  obtain ⟨q,hq,hv,hcap,hgain⟩ := common_segment o g hr hn
  refine ⟨⟨?_,late g hr (fun j => ⟨_,_,_,o j,hn j,(o j).rise g hr (hn j)⟩)⟩,?_⟩
  · choose w hw hs h' using fun j => (o j).nearby g hr (hn j) hq hv (hgain j)
    exact ⟨w,keeps_early g hr (fun j => (o j).path) hw hs hdis,h'⟩
  · intro z' hr' he'
    exact other_evidence g hr' hk hl (fun j =>
      ⟨m j,n j,hm j,hn j,by linarith only [hgain j,hcap]⟩) he'

end TetrominoDeposition.Shells.Count
