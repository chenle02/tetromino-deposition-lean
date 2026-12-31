/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofFaces.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Travel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Cell.PhysicalConfinement Cell.Chord

variable {n : Counts} {x y q d : ℤ} {t : Time} {l : List ℤ} {z b ζ : ℝ}

/-- Cut each of the two routes at the same time. The two later legs
read prefixes of l. Converting either prefix preserves its endpoint. -/
lemma ordinary_iff (hr : word n M 0 y (Ioc 0 t) l x q)
    (hd : Route n (marks full) 0 y (Ioc 0 t) l x d) {r : Time} (h : r ≤ t) (p : ℤ) :
    sqModOrdCut n M 0 t l x y q r p ↔ modOrdCut n (marks full) 0 t l x y d r p := by
  constructor
  · rintro ⟨a,e,_,_,ha,_,he,_⟩
    obtain ⟨j,hj⟩ := PhysicalModulus.modOrdCut_of_route bot_le h hd
    have h₀ := hj
    obtain ⟨a',e',_,_,ha',_,he',_⟩ := h₀
    obtain ⟨_,hc⟩ := ha.1
    have hp : p = j := (StripPath.agree hc ha' (he.symm.trans he')).1
    exact hp.symm ▸ hj
  · rintro ⟨a,e,_,_,ha,_,he,_⟩
    obtain ⟨j,hj⟩ := sqModOrdCut_of_route bot_le h hr
    have h₀ := hj
    obtain ⟨a',e',_,_,ha',_,he',_⟩ := h₀
    obtain ⟨_,hc⟩ := ha'.1
    have hp : p = j := (StripPath.agree ha hc (he.symm.trans he')).1
    exact hp.symm ▸ hj

lemma faces_iff (hr : word n M 0 y (Ioc 0 t) l x q)
    (hd : Route n (marks full) 0 y (Ioc 0 t) l x d) {r : Time} (h : r ≤ t) (e : Bool) (p : ℤ) :
    sqModCutPos n M 0 t l x y q r e p ↔ modCutPos n (marks full) 0 t l x y d r e p := by
  cases e
  · exact ordinary_iff hr hd h p
  simp only [sqModCutPos,modCutPos]
  refine or_congr (and_congr_right fun _ => ordinary_iff hr hd h p) ?_
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun u => forall_congr' fun _ => forall_congr' fun hu =>
    forall_congr' fun _ => ordinary_iff hr hd (hu.le.trans h) p

lemma strip_iff (hr : word n M 0 y (Ioc 0 t) l x q) :
    sqInPhysicalStrip n M 0 t z b ζ l x y q ↔ avoids (excluded t z b ζ) n full true t y l := by
  obtain ⟨d,hd⟩ := hr.1
  rw [← Reader.cuts_iff hd]
  simp only [sqInPhysicalStrip,inPhysicalStrip,zero_add]
  exact forall_congr' fun r => forall_congr' fun e => forall_congr' fun p =>
    forall_congr' fun h => imp_congr_left (faces_iff hr hd h.2 e p)

lemma full_agree {X Y : Counts × Bits} {F : ℤ → Set Time}
    (he : sameExterior t F X Y) :
    sameExterior t F (X.1,full) (Y.1,full) := by
  intro i r hr ho g
  exact ⟨fun h => ⟨(exterior_ring he hr ho h.1).1,h.2⟩,
    fun h => ⟨(exterior_ring he.symm hr ho h.1).1,h.2⟩⟩

section

variable {w t : Time} {n : Counts} {a : Marks} {x y q : ℤ}
  {cs : List ℤ} {ζ z b : ℝ}

lemma output_cut (hr : word n a w y (Ioc w (w+t)) cs x q) :
    sqModCutPos n a w (w+t) cs x y q (w+t) false y := by
  have ha : word n a (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    ⟨⟨_,.stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim⟩,rfl⟩
  exact ⟨[],cs,0,q,ha,hr,rfl,(add_zero _).symm⟩

lemma strip_start (hr : word n a w y (Ioc w (w+t)) cs x q)
    (hs : sqInPhysicalStrip n a w t z b ζ cs x y q) :
    |(y:ℝ) - z| ≤ 4 * ζ * b^2 := by
  simpa [modBackAge] using hs (w+t) false y ⟨le_self_add,le_rfl⟩ (output_cut hr)

end

section
variable {n : Counts} {a : Marks} {w t : Time} {v₀ z b ζ K H Y : ℝ}

lemma free_objective (h : ∀ u : ℝ, u ∈ sqModObjSet n a w t v₀ b 1 z → u ≤ H)
    (x y q : ℤ) (hw : q ∈ prices n a w (w + t) x y) (hy : |(y:ℝ) - z| ≤ b^2) :
    ((q:ℝ) - (t:ℝ)*v₀)/b ≤ H := by
  obtain ⟨cs,hr⟩ := hw
  exact h _ ⟨x,y,q,cs,w+t,false,y,hr,hy,⟨le_self_add,le_rfl⟩,output_cut hr,by simp⟩

lemma strip_under_free (hζ : ζ < 1/8)
    (h : ∀ u : ℝ, u ∈ sqModObjSet n a w t v₀ b 1 z → u ≤ H)
    (hs : IsGreatest (sqPhysicalStripValues n a w t z v₀ b ζ K) Y) :
    -K ≤ Y ∧ Y ≤ max (-K) H := by
  refine ⟨hs.2 (mem_insert _ _),?_⟩
  rcases hs.1 with rfl|⟨x,y,q,cs,hr,hm,rfl⟩
  · exact le_max_left _ _
  · refine le_max_of_le_right (free_objective h x y q ⟨cs,hr⟩ ((strip_start hr hm).trans ?_))
    exact mul_le_of_le_one_left (sq_nonneg b) (by linarith)

end

end Strip

end TetrominoDeposition.Sh.PhysicalScale
