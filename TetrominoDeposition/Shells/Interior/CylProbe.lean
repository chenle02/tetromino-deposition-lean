/-
Le Chen. Testing cylinder paths on signed launch layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylSlice
public import TetrominoDeposition.Shells.Interior.CylGap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {p q : History} {a T h : ℝ} {X : AxisZ}

def cylMeet (a T x z : ℝ) (X : AxisZ) (p q : History) : Prop :=
  ∃ (r : ℚ) (i : Probe),
    let c := probe (before r) (after (a+T)) i X
    time c ∈ Ioo x z ∧ IsLayer none c ∧ c ∈ Icc (before a) (after (a+T)) ∧
      p.site c = q.site c

def cylClose (a T h : ℝ) (X : AxisZ) (p q : History) : Prop :=
  ∀ i : Probe, let c := probe (before a) (after (a+T)) i X
    c ∈ Icc (before a) (after (a+T)) → |(p.site c : ℝ)-q.site c| ≤ h

lemma cyl_close_iff (hX : RegularAxis X) (hp : slab a T X p) (hq : slab a T X q) :
    p.Close q none h ↔ cylClose a T h X p q := by
  constructor
  · intro hc i
    dsimp only
    intro hi
    have ht := probe_isLayer (a := before a) (b := after (a+T))
      (.inl rfl) (.inr (.inl rfl)) i X
    exact hc _ ((slab_on hp).mpr ⟨ht,hi⟩) ((slab_on hq).mpr ⟨ht,hi⟩)
  intro hc c hu _
  have hh := (slab_on hp).mp hu
  obtain ⟨j,_,h₁,h₂,he,hf⟩ := probe_pair hX hp.1 hq.1 (.inl rfl) hh.2.1 (after (a+T))
  rw [← he,← hf]
  exact hc j ⟨h₁,h₂.trans hh.2.2⟩

lemma cyl_meet_iff (hX : RegularAxis X) (hp : slab a T X p) (hq : slab a T X q)
    {x z : ℝ} (hx : a ≤ x) :
    (∃ c, time c ∈ Ioo x z ∧ p.MeetsAt q none c) ↔ cylMeet a T x z X p q := by
  constructor
  · rintro ⟨c,⟨h₁,h₂⟩,hu,_,he⟩
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h₁
    have hc : before r ≤ c := Prod.Lex.le_iff.mpr (.inl hr')
    obtain ⟨j,hj,hs,ht,hu',hv'⟩ := probe_pair hX hp.1 hq.1 (.inl rfl) hc (after (a+T))
    refine ⟨r,j,⟨hr.trans_le (time_mono hs),(time_mono ht).trans_lt h₂⟩,hj,
      ⟨(cyl_before (hx.trans hr.le)).trans hs,ht.trans ((slab_on hp).mp hu).2.2⟩,
      hu'.trans (he.trans hv'.symm)⟩
  rintro ⟨r,j,ht,hc,hh,he⟩
  exact ⟨_,ht,(slab_on hp).mpr ⟨hc,hh⟩,(slab_on hq).mpr ⟨hc,hh⟩,he⟩

end TetrominoDeposition.Shells.Interior
