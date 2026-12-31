/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. The same word has the
same positions on both faces for the full one-cell and upright bar marks. Only its total
reward changes.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Cell.PhysicalConfinement Cell.Chord

variable {n : Counts} {x y q d : ℤ} {t : Time} {l : List ℤ} {z b ζ : ℝ}

/-- Cut each of the two routes at the same time. The two later legs
read prefixes of l. Converting either prefix preserves its endpoint. -/
lemma ordinary_iff (hr : Route n M 0 y (Ioc 0 t) l x q)
    (hd : Route n (marks full) 0 y (Ioc 0 t) l x d) {r : Time} (h : r ≤ t) (p : ℤ) :
    modOrdCut n M 0 t l x y q r p ↔ modOrdCut n (marks full) 0 t l x y d r p := by
  constructor
  · rintro ⟨a,e,_,_,ha,_,he,_⟩
    obtain ⟨j,hj⟩ := PhysicalModulus.modOrdCut_of_route bot_le h hd
    have h₀ := hj
    obtain ⟨a',e',_,_,ha',_,he',_⟩ := h₀
    obtain ⟨_,hc⟩ := (Upright.forward ha).1
    have hp : p = j := (StripPath.agree hc ha' (he.symm.trans he')).1
    exact hp.symm ▸ hj
  · rintro ⟨a,e,_,_,ha,_,he,_⟩
    obtain ⟨j,hj⟩ := PhysicalModulus.modOrdCut_of_route bot_le h hr
    have h₀ := hj
    obtain ⟨a',e',_,_,ha',_,he',_⟩ := h₀
    obtain ⟨_,hc,_⟩ := Upright.backward ha
    have hp : p = j := (Modulus.prefix_agree hc ha' (he.symm.trans he')).1
    exact hp.symm ▸ hj

lemma faces_iff (hr : Route n M 0 y (Ioc 0 t) l x q)
    (hd : Route n (marks full) 0 y (Ioc 0 t) l x d) {r : Time} (h : r ≤ t) (e : Bool) (p : ℤ) :
    modCutPos n M 0 t l x y q r e p ↔ modCutPos n (marks full) 0 t l x y d r e p := by
  cases e
  · exact ordinary_iff hr hd h p
  simp only [modCutPos]
  refine or_congr (and_congr_right fun _ => ordinary_iff hr hd h p) ?_
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun u => forall_congr' fun _ => forall_congr' fun hu =>
    forall_congr' fun _ => ordinary_iff hr hd (hu.le.trans h) p

lemma strip_iff (hr : Route n M 0 y (Ioc 0 t) l x q) :
    inPhysicalStrip n M 0 t z b ζ l x y q ↔ avoids (excluded t z b ζ) n full true t y l := by
  obtain ⟨d,hd⟩ := (Upright.forward hr).1
  rw [← Reader.cuts_iff hd]
  simp only [inPhysicalStrip,zero_add]
  exact forall_congr' fun r => forall_congr' fun e => forall_congr' fun p =>
    forall_congr' fun h => imp_congr_left (faces_iff hr hd h.2 e p)

lemma full_agree {X Y : Counts × Bits} {F : ℤ → Set Time}
    (he : sameExterior t F X Y) :
    sameExterior t F (X.1,full) (Y.1,full) := by
  intro i r hr ho g
  exact ⟨fun h => ⟨(exterior_ring he hr ho h.1).1,h.2⟩,
    fun h => ⟨(exterior_ring he.symm hr ho h.1).1,h.2⟩⟩

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
