/- Le Chen. D1–D3, IV.1. Read and concatenate square connections. Adapted from
Shells.GainLinks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Pay
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Reader
public import TetrominoDeposition.Shells.GainLinks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Interior (InBand)

variable {X : AxisZ} {a s s' v r r' : ℝ} {I I' J : Set ℤ} {y : ℤ}

/-- Every pair of I × I' is connected inside J in duration s at cost at most r. -/
def Links (a s v r : ℝ) (I I' J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I', ∃ p, InBand (before a) (before (a+s)) J X p ∧
    p.start = i ∧ p.finish = j ∧ cost v p ≤ r

private lemma one_read (a s v r : ℝ) (J : Set ℤ) (i j : ℤ) :
    Visible id (fun X => ∃ p, InBand (before a) (before (a+s)) J X p ∧
      p.start = i ∧ p.finish = j ∧ cost v p ≤ r) := by
  have h : Visible id (link (before a) (before (a+s)) J i j v r) :=
    link_read _ _ _ _ _ _ _
  refine h.congr fun X _ => exists_congr fun p => ?_
  unfold InBand Endpoints
  tauto

lemma links_read (a s v r : ℝ) (I I' J : Set ℤ) : ∃ A, Reads (Links a s v r I I' J) A := by
  change Visible id (Links a s v r I I' J)
  have h : Visible id (fun X => ∀ i : I, ∀ j : I', ∃ p,
      InBand (before a) (before (a+s)) J X p ∧ p.start = i ∧ p.finish = j ∧ cost v p ≤ r) :=
    Visible.all fun i => Visible.all fun j => one_read a s v r J i j
  exact h.congr fun X _ => by simp only [Links,Subtype.forall]

lemma links_local {D : Region} (h1 : D.lo ≤ a) (h2 : a+s ≤ D.hi) (h3 : J ⊆ D.sites)
    {A : Set AxisZ} (hA : Reads (Links a s v r I I' J) A) : D.Local (fun X => X ∈ A) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → Links a s v r I I' J X → Links a s v r I I' J Y := by
    intro X Y he hx i hi j hj
    obtain ⟨p,⟨hp,hc⟩,hh⟩ := hx i hi j hj
    refine ⟨p,⟨Interior.cyl_persist hp hc fun t ht z hz => ?_,hc⟩,hh⟩
    exact he t ⟨h1.trans ht.1,ht.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hA.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hA.2 Y hY).symm))
  exact fun t ht z hz => (he t ht z hz).symm

/-- Two connections through the site y. -/
lemma links_join (h : Cutting X) (h1 : Links a s v r I {y} J X)
    (h2 : Links (a+s) s' v r' {y} I' J X) : Links a (s+s') v (r+r') I I' J X := by
  intro i hi j hj
  obtain ⟨p,⟨hp,hc⟩,h3,h4,h5⟩ := h1 i hi y rfl
  obtain ⟨q,⟨hq,hd⟩,h6,h7,h8⟩ := h2 y rfl j hj
  have he : p.finish = q.start := h4.trans h6.symm
  obtain ⟨h9,h10⟩ := Diameter.splice_two h hp hq he
  refine ⟨p.join q,⟨?_,Interior.cyl_join h hp hq he hc hd⟩,h3,h10.trans h7,?_⟩
  · rwa [← add_assoc]
  · rw [join_cost v (hp.2.2.trans hq.2.1.symm)]
    exact add_le_add h5 h8

end TetrominoDeposition.Sh.Crossing.Confined.Gain
