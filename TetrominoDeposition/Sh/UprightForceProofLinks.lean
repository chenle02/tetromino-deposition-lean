/-
Le Chen. T:sh-order, I10f. Reading and joining connections. Adapted from
Shells.GainLinks. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofViews
public import TetrominoDeposition.Shells.GainLinks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Diameter
open Interior (InBand)

variable {X : AxisZ} {a s s' v r r' : ℝ} {I I' J : Set ℤ} {y : ℤ}

lemma visible_paths {x y : Layer} {F : AxisZ → History → Prop}
    (h : ∀ i, Visible id (fun X => F X (readHistory x y i X))) :
    Visible id (fun X => ∃ p, p.Across X none x y ∧ F X p) := by
  have key : Visible id (fun X => ∃ i, X ∈ readSet x y i ∧ F X (readHistory x y i X)) :=
    Visible.ex fun i => (Visible.of_meas (readSet_meas x y i)).and (h i)
  refine key.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨i,hi,hi'⟩
    exact ⟨_,readHistory_valid hX hi,hi'⟩
  · rintro ⟨p,hp,hp'⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,hp'⟩

lemma visible_band (x y : Layer) (J : Set ℤ) (i : Script) :
    Visible id (fun X => X ∈ readSet x y i → (readHistory x y i X).Confined none J) := by
  have key : Visible id (fun X => X ∈ readSet x y i → ∀ j, probe x y j X ∈ Icc x y →
      (readHistory x y i X).site (probe x y j X) ∈ J) :=
    (Visible.of_meas (readSet_meas x y i)).imp (Visible.all fun j =>
      (Visible.of_meas ((probe_read x y j).inside x y)).imp
        (Visible.of_meas ((read_site x y i (probe_read x y j)) (to_countable J).measurableSet)))
  exact key.congr fun X hx => forall_congr' fun hi =>
    (Interior.cyl_confines_iff hx (readHistory_valid hx hi)).symm

lemma links_read (a s v r : ℝ) (I I' J : Set ℤ) : ∃ A, Reads (Links a s v r I I' J) A := by
  let x := before a
  let y := before (a+s)
  have key (l u : ℤ) : Visible id (fun X => ∃ i, X ∈ readSet x y i ∧
      (X ∈ readSet x y i → (readHistory x y i X).Confined none J) ∧
      (readHistory x y i X).start = l ∧ (readHistory x y i X).finish = u ∧
      cost v (readHistory x y i X) ≤ r) := by
    exact Visible.ex fun i => (Visible.of_meas (readSet_meas x y i)).and
      ((visible_band x y J i).and
        ((Visible.of_meas (measurableSet_eq_fun (read_start x y i) measurable_const)).and
          ((Visible.of_meas (measurableSet_eq_fun (read_finish x y i) measurable_const)).and
            (Visible.of_meas (measurableSet_le (LocalBox.cost_read v x y i) measurable_const)))))
  have h := Visible.all fun l : I => Visible.all fun u : I' => key l u
  change Visible id (Links a s v r I I' J)
  refine h.congr fun X hX => ⟨?_,?_⟩
  · intro h l hl u hu
    obtain ⟨i,hi,hJ,hs,hf,hc⟩ := h ⟨l,hl⟩ ⟨u,hu⟩
    exact ⟨_,⟨readHistory_valid hX hi,hJ hi⟩,hs,hf,hc⟩
  · intro h l u
    obtain ⟨p,⟨hp,hJ⟩,hs,hf,hc⟩ := h l l.property u u.property
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,fun _ => hJ,hs,hf,hc⟩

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
  · rw [Ordinary.joined Repetition.additive v (hp.2.2.trans hq.2.1.symm)]
    exact add_le_add h5 h8

end TetrominoDeposition.Sh.Upright.Forcing
