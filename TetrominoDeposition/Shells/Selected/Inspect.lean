/-
Le Chen. Reading an extreme winner by comparisons at countably many layers. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.Exposure
public import TetrominoDeposition.Shells.Diameter.SeeWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Visible Layout LayerRead Probe probe probe_read probe_pair slab_on
  layer_const maximum_iff maximum_unique)

variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t : ℝ} {X : AxisZ} {p q : History} {L : Test}

lemma chosen_slab (h : Chosen T site r right X p) : slab 0 T X p := by
  obtain ⟨_,_,_,hs,_⟩ := h.1
  exact hs.1

lemma winner_score {P : History → Prop} {f : Price} {s : ℝ}
    (hs : Maximum P f ↑s) : Winner P f p ↔ Scores P f p s := by
  constructor
  · rintro ⟨u,w,hu,hp,hw⟩
    rwa [maximum_unique hs hu,sub_eq_zero.mp hw.symm]
  · exact fun hp => ⟨s,s,hs,hp,(sub_self s).symm⟩

def LeadsAt (right : Bool) (p q : History) (c : Layer) : Prop :=
  if right then q.site c ≤ p.site c else p.site c ≤ q.site c

def Fall (right : Bool) (T : ℝ) (X : AxisZ) (p q : History) : Prop :=
  ∃ j : Probe, let c := probe (before 0) (after (0+T)) j X
    (IsLayer none c ∧ c ∈ Icc (before 0) (after (0+T))) ∧ ¬ LeadsAt right p q c

lemma fall_iff (hX : RegularAxis X) (hp : slab 0 T X p) (hq : slab 0 T X q) :
    ¬ Fall right T X p q ↔ ∀ c, p.On none c → LeadsAt right p q c := by
  constructor
  · intro h c hc
    obtain ⟨_,ha,hb⟩ := (slab_on hp).mp hc
    obtain ⟨j,hj,hl,hu,he,he'⟩ := probe_pair hX hp.1 hq.1 (.inl rfl) ha (after (0+T))
    by_contra hn
    refine h ⟨j,⟨hj,hl,hu.trans hb⟩,?_⟩
    rwa [LeadsAt,he,he']
  · exact fun h ⟨_,hc,hf⟩ => hf (h _ ((slab_on hp).mpr hc))

lemma inspect_fall {p q : AxisZ → History} (hp : Diameter.Observed id p)
    (hq : Diameter.Observed id q) :
    Visible id (fun X => Fall right T X (p X) (q X)) := by
  refine Visible.ex fun j => ?_
  have hc := probe_read (before 0) (after (0+T)) j
  refine Visible.and (Visible.of_meas (hc.ordinary.inter (hc.inside _ _))) (Visible.neg ?_)
  cases right
  · exact Visible.of_meas (measurableSet_le (hp.site _ hc) (hq.site _ hc))
  · exact Visible.of_meas (measurableSet_le (hq.site _ hc) (hp.site _ hc))

end TetrominoDeposition.Shells.Selected
