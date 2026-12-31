/-
Le Chen. Confinement under joining and restriction. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.LocalWide
public import TetrominoDeposition.Shells.Selected.StayPositions
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {p q : History} {a b c : Layer} {X Y : AxisZ} {J : Set ℤ}

lemma cyl_join (h : Cutting X)
    (hp : p.Across X none a b) (hq : q.Across X none b c) (hf : p.finish = q.start)
    (hp' : p.Confined none J) (hq' : q.Confined none J) :
    (p.join q).Confined none J := by
  obtain ⟨hl,hr⟩ := Selected.joined_sites h hp hq hf
  intro d hd
  have hu : a ≤ d := hp.2.1.symm.trans_le hd.2.1
  have hv : d ≤ c := hd.2.2.trans_eq hq.2.2
  rcases le_total d b with he|he
  · rw [hl d ⟨hu,he⟩]
    exact hp' d ⟨hd.1,hp.2.1.trans_le hu,he.trans_eq hp.2.2.symm⟩
  rw [hr d ⟨he,hv⟩]
  exact hq' d ⟨hd.1,hq.2.1.trans_le he,hv.trans_eq hq.2.2.symm⟩

lemma cyl_restrict (h : Cutting X) (hp : p.Valid X none) (hc : p.Confined none J)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    (p.restrict a b).Confined none J := by
  intro c hd
  rw [(h.1 p none hp a b ha hb hw).2 c hd.2]
  exact hc c ⟨hd.1,hw.1.trans hd.2.1,hd.2.2.trans hw.2.2⟩

lemma cyl_persist (hp : p.Across X none a b) (hc : p.Confined none J)
    (he : ∀ t ∈ Icc (time a) (time b), ∀ z : Tag, z.1 ∈ J →
      (Launch X t z ↔ Launch Y t z)) : p.Across Y none a b := by
  apply splice_persist hp
  intro t h₁ h₂ e
  apply he t ⟨time_mono h₁,time_mono h₂⟩
  exact hc _ ⟨.inl rfl,hp.2.1.trans_le h₁,
    ((splice_before_lt_after t).le.trans h₂).trans_eq hp.2.2.symm⟩

/-- The exterior tables and cylinder tests use all sites on the
layers of a path, including both sides of each launch. -/
lemma cyl_confines_iff (h : RegularAxis X) (hp : p.Across X none a b) :
    p.Confined none J ↔ ∀ j, probe a b j X ∈ Icc a b → p.site (probe a b j X) ∈ J := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  refine ⟨fun hc j hj => hc _ ⟨probe_isLayer ha hb j X,by rwa [hp.2.1,hp.2.2]⟩,?_⟩
  intro hc c hd
  obtain ⟨j,_,h₁,h₂,he,_⟩ := probe_pair h hp.1 hp.1 ha (hp.2.1.symm.trans_le hd.2.1) b
  rw [← he]
  exact hc j ⟨h₁,h₂.trans (hd.2.2.trans_eq hp.2.2)⟩

end TetrominoDeposition.Shells.Interior
