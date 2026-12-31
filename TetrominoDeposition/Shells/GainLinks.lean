/-
Le Chen. All pairs of two sets connected inside a box: measurability, monotonicity,
locality and composition. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ForceEvent
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.GainLinks

open Cell (AxisZ)
open Diameter (panel Region Visible)
open Interior (InBand)
open ForceEvent

variable {X Y : AxisZ} {a s s' v r r' : ℝ} {I I' J : Set ℤ} {y : ℤ}

/-- Every pair of I × I' is connected inside J in duration s at cost at most r. -/
def Links (a s v r : ℝ) (I I' J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I', ∃ p, InBand (before a) (before (a+s)) J X p ∧
    p.start = i ∧ p.finish = j ∧ p.cost v ≤ r

private lemma one_read (a s v r : ℝ) (J : Set ℤ) (i j : ℤ) :
    Visible id (fun X => ∃ p, InBand (before a) (before (a+s)) J X p ∧
      p.start = i ∧ p.finish = j ∧ p.cost v ≤ r) := by
  have h : Visible id (fun X => ∃ p, InBand (before a) (before (a+s)) J X p ∧
      (p.start = i ∧ p.finish = j ∧
        v * (time (before (a+s)) - time (before a)) - (p.reward:ℝ) ≤ r)) :=
    Interior.cyl_visible measurable_id fun p hp =>
      (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and
          (Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const)))
  refine h.congr fun X _ => exists_congr fun p => and_congr_right fun hp => ?_
  rw [across_cost hp.1]

lemma links_read (a s v r : ℝ) (I I' J : Set ℤ) : ∃ A, Reads (Links a s v r I I' J) A := by
  change Visible id (Links a s v r I I' J)
  have h : Visible id (fun X => ∀ i : I, ∀ j : I', ∃ p,
      InBand (before a) (before (a+s)) J X p ∧ p.start = i ∧ p.finish = j ∧ p.cost v ≤ r) :=
    Visible.all fun i => Visible.all fun j => one_read a s v r J i j
  exact h.congr fun X _ => by simp only [Links,Subtype.forall]

lemma inserted_ends (h : Cutting X) (h' : Cutting Y) {t : ℝ} {z : Cell.Tag}
    (hq : ∀ u, ¬ Launch X t u) (hn : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    {p : History} (hp : InBand (before a) (before (a+s)) J X p) (v : ℝ) :
    ∃ q, InBand (before a) (before (a+s)) J Y q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.cost v ≤ p.cost v := by
  obtain ⟨q,hq',hs,hf,hr,he⟩ := Selected.stay_insert h h' hq hn hp.1
  refine ⟨q,⟨hq',fun c hc => ?_⟩,hs,hf,?_⟩
  · have hm : c ∈ Icc (before a) (before (a+s)) := by
      rw [← hq'.2.1,← hq'.2.2]; exact hc.2
    rw [he c hc.1 hm]
    exact hp.2 c ⟨hc.1,by rw [hp.1.2.1,hp.1.2.2]; exact hm⟩
  · rw [across_cost hq',across_cost hp.1]
    exact sub_le_sub_left (Int.cast_le.mpr hr) _

lemma links_increasing (cut : ∀ X, RegularAxis X → Cutting X) {A : Set AxisZ}
    (hA : Reads (Links a s v r I I' J) A) (D : Region) : D.Increasing A := by
  refine increasing_of cut hA (fun X Y h h' t z hq hn hx i hi j hj => ?_) D
  obtain ⟨p,hp,h1,h2,h3⟩ := hx i hi j hj
  obtain ⟨q,hq',h4,h5,h6⟩ := inserted_ends h h' hq hn hp v
  exact ⟨q,hq',h4.trans h1,h5.trans h2,h6.trans h3⟩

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
  · rw [Variables.cost_join v (hp.2.2.trans hq.2.1.symm)]
    exact add_le_add h5 h8

lemma gain_iff {S : Variables.Scales} {t z A H D : ℝ} :
    Diameter.Gain S v a t z A H D X ↔ Links a t v (-(H*S.B t)) (siteWindow z (A*S.W t))
      (siteWindow z (A*S.W t)) (siteWindow z (D*S.W t)) X := by
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => exists_congr fun p => ?_
  unfold InBand panel
  tauto

end TetrominoDeposition.Shells.GainLinks
