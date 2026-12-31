/-
Le Chen. Site tests and disjointness of a crossing from the chosen winner. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.InspectChosen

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

lemma inspect_pass {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, L.passes v a t X p ∧ E X p) := by
  have H : Visible id (fun X => ∃ p : History, slab a t X p ∧
      (v*((a+t)-a) - p.reward ≤ L.cap ∧ ∀ j, p.site (L.cut j) ∈ L.allowed j) ∧ E X p) := by
    refine Visible.path measurable_id fun p hp => Visible.and (Visible.and
      (Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const))
      (Visible.all fun j => ?_)) (h p hp)
    exact Visible.of_meas ((hp.site _ (layer_const (L.cut j))) (Set.to_countable _).measurableSet)
  refine H.congr fun X _ => exists_congr fun p => ?_
  simp only [Test.passes, and_assoc]
  exact and_congr_right fun hp => by rw [History.cost, History.duration,hp.2.1,hp.2.2];rfl

lemma passing_reads (L : Test) (v a t : ℝ) :
    ∃ E, Reads (fun X => ∃ p, L.passes v a t X p) E := by
  have h := inspect_pass (L := L) (v := v) (a := a) (t := t)
    (E := fun _ _ => True) fun _ _ => Visible.const _
  exact h.congr fun _ _ => by simp

def StandsApart (a t : ℝ) (X : AxisZ) (p q : History) : Prop :=
  ∀ j : Probe, let c := probe (before a) (after (a+t)) j X
    (IsLayer none c ∧ c ∈ Icc (before a) (after (a+t))) → p.site c ≠ q.site c

lemma inspect_apart {p q : AxisZ → History} (hp : Diameter.Observed id p)
    (hq : Diameter.Observed id q) :
    Visible id (fun X => StandsApart a t X (p X) (q X)) := by
  refine Visible.all fun j => ?_
  have hc := probe_read (before a) (after (a+t)) j
  exact Visible.imp (Visible.of_meas (hc.ordinary.inter (hc.inside _ _)))
    (Visible.neg (Visible.of_meas (measurableSet_eq_fun (hp.site _ hc) (hq.site _ hc))))

lemma apart_iff (hX : RegularAxis X) (hp : slab a t X p) (hq : slab 0 T X q)
    (h : Icc (before a) (after (a+t)) ⊆ Icc (before 0) (after (0+T))) :
    p.Apart q none ↔ StandsApart a t X p q := by
  constructor
  · intro ha j _ hc he
    exact ha _ ⟨(slab_on hp).mpr hc,(slab_on hq).mpr ⟨hc.1,h hc.2⟩,he⟩
  · rintro ha c ⟨hc,_,he⟩
    obtain ⟨_,hl,hr⟩ := (slab_on hp).mp hc
    obtain ⟨j,hj,h₁,h₂,hp',hq'⟩ := probe_pair hX hp.1 hq.1 (.inl rfl) hl (after (a+t))
    exact ha j ⟨hj,h₁,h₂.trans hr⟩ (hp'.trans (he.trans hq'.symm))

lemma avoiding_reads (L : Test) (v : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (h : Icc (before a) (after (a+t)) ⊆ Icc (before 0) (after (0+T))) :
    ∃ F, Reads (Avoiding v T a t site r right L) F := by
  have H : Visible id (fun X => ∃ q, Chosen T site r right X q ∧
      ∃ p, L.passes v a t X p ∧ StandsApart a t X p q) :=
    inspect_chosen fun q hq => inspect_pass fun p hp => inspect_apart hp hq
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨q,hq,p,hp,ha⟩
    exact ⟨q,p,hq,hp,(apart_iff hX hp.1 (chosen_slab hq) h).mpr ha⟩
  · rintro ⟨q,p,hq,hp,ha⟩
    exact ⟨q,hq,p,hp,(apart_iff hX hp.1 (chosen_slab hq) h).mp ha⟩

end TetrominoDeposition.Shells.Selected
